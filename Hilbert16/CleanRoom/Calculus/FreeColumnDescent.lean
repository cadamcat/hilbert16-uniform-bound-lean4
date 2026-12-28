import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.CapGapColumn
import Hilbert16.CleanRoom.Calculus.FreeColumnJets
import Hilbert16.CleanRoom.Calculus.PreparedCapNativeFormula
import Hilbert16.PackageProofs.PathEstimates.Construction.CxBoundary
import Hilbert16.PackageProofs.PathEstimates.Construction.CxFree
import Hilbert16.PackageProofs.PathEstimates.Construction.CxGood
import Hilbert16.PackageProofs.PathEstimates.Construction.CxTower
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCalc
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCap
import Hilbert16.PackageProofs.PathEstimates.Construction.RealClasses
import Hilbert16.PackageProofs.PathEstimates.Construction.RealPaths
import Hilbert16.PackageProofs.PathEstimates.Construction.TowerCompare
import Hilbert16.PackageProofs.PathEstimates.Construction.VertCalc
/-! # The descent through the free rules at one column

The two vertical jets of all free logarithms and of the gaps between adjacent free nodes are
bounded on their angular segments, with constants fixed before the path and the column.
Source: `02-flags.tex:288–336,389–404,426–552`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.PathEstimates

variable {m k : ℕ} {F : FlagSignature m k}

theorem segment_mono {P : FreePath F} {u : ℝ} {i j : Fin m} (positive : 0 < P.rate j u)
    (order : P.rate j u ≤ P.rate i u) : nodeSegment P u i ⊆ nodeSegment P u j := by
  have h : 8 / P.rate i u ≤ 8 / P.rate j u := div_le_div_of_nonneg_left (by norm_num) positive order
  exact Ioo_subset_Ioo (neg_le_neg h) h

theorem VJ.restrict {S : ℕ} {M : ℝ} {g : ℝ → ℂ} {U V : Set ℝ} (h : VJ S M g V) (sub : U ⊆ V) :
    VJ S M g U := fun w hw => h w (sub hw)

/-- The free logarithms and the gaps of adjacent free nodes have controlled vertical jets at
every regular column. Source: `02-flags.tex:288–336,389–404,426–552`. -/
theorem freeColumn_jets (F : FlagSignature m k) {C : ℝ} (hC : 1 ≤ C) (p : ℕ) :
    ∃ (floor K : ℝ) (q : ℕ), 1 ≤ floor ∧ 0 ≤ K ∧ ∀ (P : FreePath F) (u : ℝ), FollowsFreeRules P →
      FreeColumn P u floor C p → ∀ l : Fin k,
        VJ 2 (K * P.referenceLog (F.freeNode l) u * plog q (P.referenceLog (F.freeNode l) u))
          (freeTrace P u l) (nodeSegment P u (F.freeNode l)) ∧
        ∀ l' : Fin k, (F.freeNode l').val = (F.freeNode l).val + 1 →
          VJ 2 (K * (P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode l') u) *
              plog q (P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode l') u))
            (fun w => freeTrace P u l w - freeTrace P u l' w) (nodeSegment P u (F.freeNode l)) := by
  suffices suffix : ∀ depth : ℕ, ∃ (floor K : ℝ) (q : ℕ), 1 ≤ floor ∧ 0 ≤ K ∧ ∀ (P : FreePath F) (u : ℝ),
      FollowsFreeRules P → FreeColumn P u floor C p → ∀ l : Fin k, m - (F.freeNode l).val ≤ depth →
        VJ 2 (K * P.referenceLog (F.freeNode l) u * plog q (P.referenceLog (F.freeNode l) u))
          (freeTrace P u l) (nodeSegment P u (F.freeNode l)) ∧
        ∀ l' : Fin k, (F.freeNode l').val = (F.freeNode l).val + 1 →
          VJ 2 (K * (P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode l') u) *
              plog q (P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode l') u))
            (fun w => freeTrace P u l w - freeTrace P u l' w) (nodeSegment P u (F.freeNode l)) by
    obtain ⟨floor, K, q, one, nonneg, serve⟩ := suffix m
    exact ⟨floor, K, q, one, nonneg, fun P u rules column l => serve P u rules column l (Nat.sub_le _ _)⟩
  intro depth
  induction depth with
  | zero =>
    refine ⟨1, 0, 0, le_rfl, le_rfl, ?_⟩
    intro P u _ _ l deep
    exact (by have := (F.freeNode l).isLt; omega : False).elim
  | succ depth ih =>
    obtain ⟨floor₀, K₀, q₀, one₀, nonneg₀, older⟩ := ih
    obtain ⟨Kc, qc, floorc, nonnegc, onec, cap⟩ := capGap_vertical hC p
    obtain ⟨close, slow⟩ := eventually_plog_div_le (4 * (8 + 1) ^ 2 * K₀ + 1) q₀ (show (0 : ℝ) < 1 / 8 by norm_num)
    have towers : ∀ n : ℕ, ∃ (K' : ℝ) (q' : ℕ) (floor : ℝ), 0 ≤ K' ∧ (0 < n → ∀ {f ρ : ℝ} {g : ℝ → ℂ}, 1 ≤ f →
        floor ≤ f → 0 < ρ → VSm g (Ioo (-ρ) ρ) → VJ 2 (K₀ * f * plog q₀ f) g (Ioo (-ρ) ρ) → g 0 = f →
        (∀ w ∈ Ioo (-ρ) ρ, |w| * (Real.exp^[n]) (2 * f) ≤ 8) →
        VJ 2 (K' * (Real.exp^[n]) (2 * f) ^ 2 * plog q' ((Real.exp^[n]) (2 * f)))
          (fun w => (Complex.exp^[n]) (2 * g w) ^ 2) (Ioo (-ρ) ρ)) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | positive
      · exact ⟨0, 0, 0, le_rfl, fun h => (lt_irrefl _ h).elim⟩
      · obtain ⟨K', q', floor, h, serve⟩ := tower_vertical nonneg₀ q₀ positive
        exact ⟨K', q', floor, h, fun _ => serve⟩
    choose Kt qt floort nonnegt tower using towers
    let Ks := ∑ n ∈ Finset.range (m + 1), Kt n
    let qs := ∑ n ∈ Finset.range (m + 1), qt n
    have Ks0 : 0 ≤ Ks := Finset.sum_nonneg fun n _ => nonnegt n
    let K := K₀ + 1 + Kc + Ks
    let q := q₀ + qc + qs
    let floor := 16 + floor₀ + floorc + |close| + ∑ n ∈ Finset.range (m + 1), |floort n|
    have fs0 : 0 ≤ ∑ n ∈ Finset.range (m + 1), |floort n| := Finset.sum_nonneg fun n _ => abs_nonneg _
    have K0 : 0 ≤ K := by positivity
    have floor16 : 16 ≤ floor := by dsimp only [floor]; linarith only [one₀, onec, abs_nonneg close, fs0]
    refine ⟨floor, K, q, by linarith only [floor16], K0, ?_⟩
    intro P u rules column l deep
    have past := column.started
    have column₀ : FreeColumn P u floor₀ C p :=
      column.mono (by dsimp only [floor]; linarith only [onec, abs_nonneg close, fs0])
    let f (i : Fin m) := P.referenceLog i u
    let L (i : Fin m) := P.rate i u
    have f16 (l : Fin k) : 16 ≤ f (F.freeNode l) := floor16.trans (column.value l)
    have f1 (l : Fin k) : 1 ≤ f (F.freeNode l) := by linarith only [f16 l]
    have L8 (l : Fin k) : 8 ≤ L (F.freeNode l) := by have := column.rate l; have := f16 l; dsimp only [f, L] at *; linarith
    have Lpos (l : Fin k) : 0 < L (F.freeNode l) := by linarith only [L8 l]
    have order (l l' : Fin k) (h : F.freeNode l ≤ F.freeNode l') :
        nodeSegment P u (F.freeNode l) ⊆ nodeSegment P u (F.freeNode l') :=
      segment_mono (Lpos l') (column.order l l' h)
    have fmono (l l' : Fin k) (h : F.freeNode l < F.freeNode l') : f (F.freeNode l') ≤ f (F.freeNode l) := by
      have := column.gap l l' h
      dsimp only [f]
      linarith only [this, floor16]
    have g16 (l l' : Fin k) (h : F.freeNode l < F.freeNode l') : 16 ≤ f (F.freeNode l) - f (F.freeNode l') :=
      floor16.trans (column.gap l l' h)
    have U : IsOpen (nodeSegment P u (F.freeNode l)) := isOpen_Ioo
    have sm (l' : Fin k) (V : Set ℝ) : VSm (freeTrace P u l') V := freeTrace_smooth P rules u l' V
    have real (l' : Fin k) : freeTrace P u l' 0 = (f (F.freeNode l') : ℂ) := freeTrace_zero P past l'
    by_cases previous : m - (F.freeNode l).val ≤ depth
    · obtain ⟨node, gaps⟩ := older P u rules column₀ l previous
      refine ⟨node.mono (polylog_mono nonneg₀ ?_ ?_ (f1 l)), fun l' next => (gaps l' next).mono (polylog_mono nonneg₀ ?_ ?_ ?_)⟩
      · dsimp only [K]; linarith only [nonnegc, Ks0]
      · dsimp only [q]; omega
      · dsimp only [K]; linarith only [nonnegc, Ks0]
      · dsimp only [q]; omega
      · have := g16 l l' (Fin.lt_def.mpr (by omega))
        dsimp only [f] at this
        linarith only [this]
    have later (l' : Fin k) (h : F.freeNode l < F.freeNode l') :
        VJ 2 (K₀ * f (F.freeNode l') * plog q₀ (f (F.freeNode l'))) (freeTrace P u l')
          (nodeSegment P u (F.freeNode l')) := by
      refine (older P u rules column₀ l' ?_).1
      have := Fin.lt_def.mp h
      have := (F.freeNode l').isLt
      omega
    have unit : 1 ≤ plog q (f (F.freeNode l)) := one_le_plog (f1 l) q
    obtain ⟨A, r, B, η, rule⟩ := id rules
    rcases rule l with ⟨last, terminal⟩ | ⟨next, adjacent, plain | capped⟩ |
      ⟨d, chain, child, dpos, head, tail, links, xpos, _, formula⟩
    · have shape : freeTrace P u l = vexp 1 u := by
        funext w
        simp only [freeTrace, vexp, Complex.ofReal_one, one_mul]
        exact (terminal _).1
      have value : f (F.freeNode l) = Real.exp u := by
        have h := real l
        rw [shape] at h
        simp only [vexp, Complex.ofReal_one, one_mul, Complex.ofReal_zero, mul_zero, add_zero] at h
        rw [← Complex.ofReal_exp] at h
        exact (Complex.ofReal_injective h).symm
      refine ⟨?_, fun l' next => ?_⟩
      · rw [shape]
        refine (vexp_jets (S := 2) 1 u _).mono ?_
        rw [abs_one, one_mul, ← value]
        have K1 : 1 ≤ K := by dsimp only [K]; linarith only [nonneg₀, nonnegc, Ks0]
        have := mul_le_mul K1 unit zero_le_one K0
        have fpos : 0 ≤ f (F.freeNode l) := by linarith only [f1 l]
        have := mul_le_mul_of_nonneg_right this fpos
        dsimp only [f] at *
        linarith only [this]
      · have := (F.freeNode l').isLt
        omega
    · obtain ⟨_, gapPositive, _, formula⟩ := plain
      set x₀ := Real.log (A.scale r (F.freeNode l)) - Real.log (A.scale r (F.freeNode next))
      have after : F.freeNode l < F.freeNode next := Fin.lt_def.mpr (by omega)
      have shape (w : ℝ) : freeTrace P u l w = freeTrace P u next w + vexp x₀ (u - P.anchor) w := by
        simp only [freeTrace, vexp]
        rw [formula]
        congr 3
        push_cast
        ring
      have value : f (F.freeNode l) - f (F.freeNode next) = x₀ * Real.exp (u - P.anchor) := by
        have h := shape 0
        rw [real, real] at h
        simp only [vexp, Complex.ofReal_zero, mul_zero, add_zero] at h
        rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_add] at h
        have := Complex.ofReal_injective h
        linarith only [this]
      have increments (V : Set ℝ) : VJ 2 (f (F.freeNode l) - f (F.freeNode next)) (vexp x₀ (u - P.anchor)) V := by
        refine (vexp_jets (S := 2) x₀ (u - P.anchor) V).mono (le_of_eq ?_)
        rw [abs_of_pos gapPositive, value]
      have K1 : 1 ≤ K := by dsimp only [K]; linarith only [nonneg₀, nonnegc, Ks0]
      refine ⟨?_, fun l' other => ?_⟩
      · have sum := (VJ.restrict (later next after) (order l next after.le)).add U (increments _) (sm _ _)
          (vexp_smooth _ _ _)
        rw [show freeTrace P u l = fun w => freeTrace P u next w + vexp x₀ (u - P.anchor) w from funext shape]
        refine sum.mono ?_
        have older' := polylog_mono nonneg₀ (le_refl K₀) (show q₀ ≤ q by dsimp only [q]; omega) (f1 next)
        have grow := plog_mono (f1 next) (fmono l next after) q
        have fn0 : 0 ≤ f (F.freeNode next) := by linarith only [f1 next]
        have a := mul_le_mul (mul_le_mul_of_nonneg_left (fmono l next after) nonneg₀) grow (plog_nonneg (f1 next) q)
          (mul_nonneg nonneg₀ (by linarith only [f1 l]))
        have b := mul_le_mul_of_nonneg_left unit (by linarith only [f1 l] : 0 ≤ f (F.freeNode l))
        have c : 0 ≤ (Kc + Ks) * (f (F.freeNode l) * plog q (f (F.freeNode l))) :=
          mul_nonneg (add_nonneg nonnegc Ks0) (mul_nonneg (by linarith only [f1 l]) (by linarith only [unit]))
        dsimp only [K, f] at *
        linarith only [older', a, b, c, fn0]
      · have same : l' = next := F.freeNode.injective (Fin.ext (other.trans adjacent.symm))
        subst same
        rw [show (fun w => freeTrace P u l w - freeTrace P u l' w) = vexp x₀ (u - P.anchor) from
          funext fun w => by rw [shape w, add_sub_cancel_left]]
        refine (increments _).mono ?_
        have g1 : 1 ≤ f (F.freeNode l) - f (F.freeNode l') := by linarith only [g16 l l' after]
        have := mul_le_mul K1 (one_le_plog g1 q) zero_le_one K0
        have := mul_le_mul_of_nonneg_right this (by linarith only [g1] : 0 ≤ f (F.freeNode l) - f (F.freeNode l'))
        dsimp only [f] at *
        linarith only [this]
    · obtain ⟨_, child, owner, tuningPositive, _, _, _, _, x₀pos, formula⟩ := capped
      set x₀ := η l * A.scale r (F.freeNode child) * Real.log (η l * A.scale r (F.freeNode child) /
        (η l * A.scale r (F.freeNode child) - (Real.log (A.scale r (F.freeNode l)) - Real.log (A.scale r (F.freeNode next)))))
      have after : F.freeNode l < F.freeNode next := Fin.lt_def.mpr (by omega)
      have childAfter : F.freeNode l < F.freeNode child := owner.2.2.1
      let fc := P.referenceLog (F.freeNode child)
      have fcSmooth : Smooth fc := fun n => (P.referenceLog_smooth _).of_le (by exact_mod_cast le_top)
      have realGap (t : ℝ) (ht : P.start < t) :
          P.referenceLog (F.freeNode l) t - P.referenceLog (F.freeNode next) t = capFun x₀ P.anchor (η l) fc t :=
        (FreePath.cap_formula_at P l next child ht (x₀ := x₀) (η := η l) formula).2
      have near : capFun x₀ P.anchor (η l) fc =ᶠ[nhds u]
          fun t => P.referenceLog (F.freeNode l) t - P.referenceLog (F.freeNode next) t := by
        filter_upwards [Ioi_mem_nhds past] with t ht
        exact (realGap t ht).symm
      have diff (i : Fin m) (t : ℝ) : HasDerivAt (P.referenceLog i) (P.rate i t) t :=
        (((P.referenceLog_smooth i).differentiable (by simp)) t).hasDerivAt
      have firstFun : deriv (fun t => P.referenceLog (F.freeNode l) t - P.referenceLog (F.freeNode next) t) =
          fun t => P.rate (F.freeNode l) t - P.rate (F.freeNode next) t :=
        funext fun t => ((diff _ t).sub (diff _ t)).deriv
      have rateDiff (i : Fin m) : DifferentiableAt ℝ (P.rate i) u := by
        have d := ((contDiff_infty.mp (P.referenceLog_smooth i) 2).differentiable_iteratedDeriv 1 (by norm_num)) u
        rw [iteratedDeriv_one] at d
        exact d
      have jet1 : deriv (capFun x₀ P.anchor (η l) fc) u = P.rate (F.freeNode l) u - P.rate (F.freeNode next) u := by
        rw [near.deriv_eq, firstFun]
      have jet2 : deriv (deriv (capFun x₀ P.anchor (η l) fc)) u =
          deriv (P.rate (F.freeNode l)) u - deriv (P.rate (F.freeNode next)) u := by
        rw [near.deriv.deriv_eq, firstFun]
        exact ((rateDiff _).hasDerivAt.sub (rateDiff _).hasDerivAt).deriv
      have gapValue : f (F.freeNode l) - f (F.freeNode next) = capFun x₀ P.anchor (η l) fc u := realGap u past
      obtain ⟨bound1, bound2⟩ := column.gapJets l next adjacent
      have floorCap : floorc ≤ capFun x₀ P.anchor (η l) fc u := by
        rw [← gapValue]
        refine le_trans ?_ (column.gap l next after)
        dsimp only [floor]
        linarith only [one₀, abs_nonneg close, fs0]
      have childSlow : (4 * (8 + 1) ^ 2 * K₀ + 1) * plog q₀ (f (F.freeNode child)) ≤ 1 / 8 * f (F.freeNode child) := by
        apply slow
        refine le_trans ?_ (column.value child)
        dsimp only [floor]
        linarith only [one₀, onec, le_abs_self close, fs0]
      have closeness := trace_close nonneg₀ (f1 child) (column.rate child) childSlow (div_pos (by norm_num) (Lpos child)) le_rfl (sm child _)
        (later child childAfter) (real child) (freeTrace_deriv_zero P rules past child)
      let G : ℝ → ℂ := fun w => -(f (F.freeNode child) : ℂ) + freeTrace P u child w
      have inside := order l child childAfter.le
      have Geq (w : ℝ) : G w = freeTrace P u child w - (f (F.freeNode child) : ℂ) := by simp only [G]; ring
      have Gj (t : ℕ) (ht : 1 ≤ t) (w : ℝ) : iteratedDeriv t G w = iteratedDeriv t (freeTrace P u child) w := by
        change iteratedDeriv t (fun w => -(f (F.freeNode child) : ℂ) + freeTrace P u child w) w = _
        rw [iteratedDeriv_const_add (by omega)]
      have gapRate : f (F.freeNode l) - f (F.freeNode next) ≤ L (F.freeNode l) := by
        have h := (capFun_deriv_bounds (a := P.anchor) x₀pos tuningPositive fcSmooth (u := u)
          (show 1 ≤ deriv fc u by have := L8 child; change 1 ≤ P.rate (F.freeNode child) u; dsimp only [L] at this; linarith only [this])).1
        rw [jet1, ← gapValue] at h
        have := Lpos next
        dsimp only [L] at *
        linarith only [h, this]
      have short : 8 / L (F.freeNode l) * capFun x₀ P.anchor (η l) fc u ≤ 8 := by
        rw [← gapValue]
        calc
          _ ≤ 8 / L (F.freeNode l) * L (F.freeNode l) :=
            mul_le_mul_of_nonneg_left gapRate (div_nonneg (by norm_num) (Lpos l).le)
          _ = 8 := div_mul_cancel₀ _ (Lpos l).ne'
      have capJets := cap (a := P.anchor) (ρ := 8 / L (F.freeNode l)) (G := G) x₀pos tuningPositive fcSmooth
        floorCap (L8 child) (column.curve child) (by rw [jet1, ← gapValue]; exact bound1)
        (by rw [jet2, ← gapValue]; exact bound2) short ((VSm.const _).add (sm child _))
        (fun w hw => by rw [Geq]; exact (closeness w (inside hw)).2.2.2.1.trans (by norm_num))
        (fun w hw => by
          rw [Geq]
          refine (closeness w (inside hw)).2.2.1.trans ?_
          have : 0 ≤ L (F.freeNode child) * |w| := mul_nonneg (Lpos child).le (abs_nonneg w)
          change _ ≤ 2 * L (F.freeNode child) * |w|
          dsimp only [L] at *
          linarith only [this])
        (fun w hw => by rw [Gj 1 le_rfl]; exact (closeness w (inside hw)).2.2.2.2.1)
        (fun w hw => by rw [Gj 2 (by norm_num)]; exact (closeness w (inside hw)).2.2.2.2.2)
      rw [← gapValue] at capJets
      have shape (w : ℝ) : freeTrace P u l w - freeTrace P u next w =
          ((η l * Real.exp (fc u) : ℝ) : ℂ) * Complex.exp (G w) *
            (1 - Complex.exp (-(((expGap x₀ P.anchor u : ℝ) : ℂ) * Complex.exp (Complex.I * w)) /
              (((η l * Real.exp (fc u) : ℝ) : ℂ) * Complex.exp (G w)))) := by
        have value : ((η l * Real.exp (fc u) : ℝ) : ℂ) * Complex.exp (G w) =
            (η l : ℂ) * Complex.exp (P.freeLog ((u : ℂ) + Complex.I * w) child) := by
          rw [Geq, Complex.exp_sub, Complex.ofReal_mul, Complex.ofReal_exp]
          change (η l : ℂ) * Complex.exp (fc u : ℂ) * (Complex.exp (P.freeLog _ child) / Complex.exp (fc u : ℂ)) = _
          field_simp [Complex.exp_ne_zero]
        have source : ((expGap x₀ P.anchor u : ℝ) : ℂ) * Complex.exp (Complex.I * w) =
            (x₀ : ℂ) * Complex.exp ((u : ℂ) + Complex.I * w - (P.anchor : ℂ)) := by
          unfold expGap
          rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
          congr 2
          push_cast
          ring
        rw [value, source, neg_div]
        simp only [freeTrace]
        rw [formula ((u : ℂ) + Complex.I * w)]
        ring
      have gapJets : VJ 2 (Kc * (f (F.freeNode l) - f (F.freeNode next)) * plog qc (f (F.freeNode l) - f (F.freeNode next)))
          (fun w => freeTrace P u l w - freeTrace P u next w) (nodeSegment P u (F.freeNode l)) := by
        rw [show (fun w => freeTrace P u l w - freeTrace P u next w) = _ from funext shape]
        exact capJets
      have g1 : 1 ≤ f (F.freeNode l) - f (F.freeNode next) := by linarith only [g16 l next after]
      refine ⟨?_, fun l' other => ?_⟩
      · have sum := (VJ.restrict (later next after) (order l next after.le)).add U gapJets (sm _ _)
          ((sm l _).sub (sm next _))
        rw [show freeTrace P u l = fun w => freeTrace P u next w + (freeTrace P u l w - freeTrace P u next w) from
          funext fun w => by ring]
        refine sum.mono ?_
        have gle : f (F.freeNode l) - f (F.freeNode next) ≤ f (F.freeNode l) := by linarith only [f1 next]
        have a := (polylog_mono nonneg₀ (le_refl K₀) (show q₀ ≤ q by dsimp only [q]; omega) (f1 next)).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left (fmono l next after) nonneg₀) (plog_mono (f1 next) (fmono l next after) q)
            (plog_nonneg (f1 next) q) (mul_nonneg nonneg₀ (by linarith only [f1 l])))
        have b := (polylog_mono nonnegc (le_refl Kc) (show qc ≤ q by dsimp only [q]; omega) g1).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left gle nonnegc) (plog_mono g1 gle q)
            (plog_nonneg g1 q) (mul_nonneg nonnegc (by linarith only [f1 l])))
        have c : 0 ≤ (1 + Ks) * (f (F.freeNode l) * plog q (f (F.freeNode l))) :=
          mul_nonneg (add_nonneg zero_le_one Ks0) (mul_nonneg (by linarith only [f1 l]) (by linarith only [unit]))
        dsimp only [K, f] at *
        linarith only [a, b, c]
      · have same : l' = next := F.freeNode.injective (Fin.ext (other.trans adjacent.symm))
        subst same
        refine gapJets.mono (polylog_mono nonnegc ?_ ?_ g1)
        · dsimp only [K]; linarith only [nonneg₀, Ks0]
        · dsimp only [q]; omega
    · have chainValues (j : ℕ) (valid : j ≤ d) : (F.freeNode l).val + (j + 1) ≤ (chain ⟨j, by omega⟩).val := by
        induction j with
        | zero =>
          change (F.freeNode l).val + 1 ≤ (chain 0).val
          exact head.ge
        | succ j ih =>
          have next := Fin.lt_def.mp (links ⟨j, by omega⟩).2.1
          have previous := ih (by omega)
          change (chain ⟨j, by omega⟩).val < (chain ⟨j + 1, by omega⟩).val at next
          omega
      have terminalAfter := chainValues d le_rfl
      rw [show (⟨d, by omega⟩ : Fin (d + 1)) = Fin.last d by rfl, tail] at terminalAfter
      have after : F.freeNode l < F.freeNode child := Fin.lt_def.mpr (by omega)
      have dle : d ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by have := (F.freeNode child).isLt; omega)
      set x₀ := Real.log (A.scale r (F.freeNode l)) - ((Real.exp^[d - 1]) (A.scale r (F.freeNode child) ^ 2)) ^ 2
      let ft := f (F.freeNode child)
      let T := (Real.exp^[d]) (2 * ft)
      have shape (w : ℝ) : freeTrace P u l w =
          (Complex.exp^[d]) (2 * freeTrace P u child w) ^ 2 + vexp x₀ (u - P.anchor) w := by
        simp only [freeTrace, vexp]
        rw [formula, cexp_sq_iterate dpos]
        congr 3
        push_cast
        ring
      have value : f (F.freeNode l) = T ^ 2 + x₀ * Real.exp (u - P.anchor) := by
        have h := shape 0
        rw [real, real] at h
        simp only [vexp, Complex.ofReal_zero, mul_zero, add_zero] at h
        have inner : (2 : ℂ) * (f (F.freeNode child) : ℂ) = ((2 * ft : ℝ) : ℂ) := by push_cast; rfl
        rw [inner, complex_exp_iterate_ofReal, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
          ← Complex.ofReal_add] at h
        exact Complex.ofReal_injective h
      have x0 : 0 ≤ x₀ * Real.exp (u - P.anchor) := mul_nonneg (show 0 ≤ x₀ from xpos.le) (Real.exp_pos _).le
      have T2 : 2 * ft ≤ T := exp_iter_ge _ d
      have T32 : 32 ≤ T := by have := f16 child; dsimp only [ft] at T2; linarith only [this, T2]
      have Tf : T ^ 2 ≤ f (F.freeNode l) := by linarith only [value, x0]
      have TL : T ≤ L (F.freeNode l) := by
        have h := column.rate l
        dsimp only [f, L] at *
        nlinarith only [h, Tf, T32]
      have short (w : ℝ) (hw : w ∈ nodeSegment P u (F.freeNode l)) : |w| * T ≤ 8 := by
        have a : |w| ≤ 8 / L (F.freeNode l) := (abs_lt.mpr hw).le
        calc
          _ ≤ 8 / L (F.freeNode l) * L (F.freeNode l) := mul_le_mul a TL (by linarith only [T32]) (div_nonneg (by norm_num) (Lpos l).le)
          _ = 8 := div_mul_cancel₀ _ (Lpos l).ne'
      have towerFloor : floort d ≤ ft := by
        refine le_trans ?_ (column.value child)
        have single := Finset.single_le_sum (f := fun n => |floort n|) (fun _ _ => abs_nonneg _) dle
        change |floort d| ≤ _ at single
        dsimp only [floor]
        linarith only [single, le_abs_self (floort d), one₀, onec, abs_nonneg close]
      have top := tower d dpos (f1 child) towerFloor (div_pos (by norm_num) (Lpos l)) (sm child _)
        (VJ.restrict (later child after) (order l child after.le)) (real child) short
      have sum := top.add U (vexp_jets (S := 2) x₀ (u - P.anchor) (nodeSegment P u (F.freeNode l)))
        (fun n => (((sm child _).const_mul 2).cexp_iterate d n).pow 2)
        (vexp_smooth _ _ _)
      refine ⟨?_, fun l' other => ?_⟩
      · rw [show freeTrace P u l = _ from funext shape]
        refine sum.mono ?_
        rw [abs_of_pos xpos]
        have T1 : 1 ≤ T := by linarith only [T32]
        have Tle : T ≤ f (F.freeNode l) := by nlinarith only [Tf, T1]
        have pow : qt d ≤ q := by
          have := Finset.single_le_sum (f := qt) (fun _ _ => Nat.zero_le _) dle
          dsimp only [q, qs]
          omega
        have size : Kt d ≤ Ks := Finset.single_le_sum (fun n _ => nonnegt n) dle
        have a : Kt d * T ^ 2 * plog (qt d) T ≤ Kt d * f (F.freeNode l) * plog q (f (F.freeNode l)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left Tf (nonnegt d))
            ((plog_mono T1 Tle _).trans (plog_mono_pow (f1 l) pow)) (plog_nonneg T1 _)
            (mul_nonneg (nonnegt d) (by linarith only [f1 l]))
        have fp : 0 ≤ f (F.freeNode l) * plog q (f (F.freeNode l)) :=
          mul_nonneg (by linarith only [f1 l]) (by linarith only [unit])
        have b : x₀ * Real.exp (u - P.anchor) ≤ f (F.freeNode l) * plog q (f (F.freeNode l)) := by
          have h1 := mul_le_mul_of_nonneg_left unit (by linarith only [f1 l] : 0 ≤ f (F.freeNode l))
          have h2 := sq_nonneg T
          linarith only [value, h1, h2]
        have c := mul_le_mul_of_nonneg_right size fp
        have e := mul_nonneg (add_nonneg nonneg₀ nonnegc) fp
        dsimp only [K, f, T, ft] at *
        linarith only [a, b, c, e]
      · let zero : Fin d := ⟨0, dpos⟩
        have initial : zero.castSucc = 0 := Fin.ext rfl
        have matchNode : chain 0 = F.freeNode l' := Fin.ext (head.trans other.symm)
        have dep := (links zero).1
        rw [initial, matchNode] at dep
        exact (dep (mem_range_self l')).elim

#print axioms freeColumn_jets

end Hilbert16.CleanRoom
