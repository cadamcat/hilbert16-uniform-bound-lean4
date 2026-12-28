import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Pending.BackgroundImaginarySlope
import Hilbert16.CleanRoom.Calculus.FreeColumnCrude
import Hilbert16.CleanRoom.Calculus.FreeColumnDescent
import Hilbert16.CleanRoom.Calculus.FreeColumnJets
import Hilbert16.CleanRoom.Calculus.PreparedCapNativeFormula
import Hilbert16.CleanRoom.Calculus.PreparedNativeLineJets
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.PackageProofs.PathEstimates.Construction.CxBoundary
import Hilbert16.PackageProofs.PathEstimates.Construction.CxFree
import Hilbert16.PackageProofs.PathEstimates.Construction.CxGood
import Hilbert16.PackageProofs.PathEstimates.Construction.CxTower
import Hilbert16.PackageProofs.PathEstimates.Construction.EntireCapDefs
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCalc
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCap
import Hilbert16.PackageProofs.PathEstimates.Construction.RealClasses
import Hilbert16.PackageProofs.PathEstimates.Construction.RealPaths
import Hilbert16.PackageProofs.PathEstimates.Construction.TowerCompare
import Hilbert16.PackageProofs.PathEstimates.Construction.VertCalc
/-! # The free scales have finite jets of every order

At a regular column every vertical jet of a free logarithm on its own angular segment is at most
exponential in the logarithm. The free logarithms are entire, so the horizontal jets of the free
scales at the same points obey the same bound.
Source: `02-flags.tex:389–424,508–552`; `04-calculus.tex:46–57`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.PathEstimates

theorem crude_add {a b X : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : 1 ≤ X) :
    Real.exp (a * X) + Real.exp (b * X) ≤ Real.exp ((a + b + 1) * X) := by
  have X0 : 0 ≤ X := zero_le_one.trans hX
  have h1 : 1 ≤ Real.exp (a * X) := Real.one_le_exp (mul_nonneg ha X0)
  have h2 : 1 ≤ Real.exp (b * X) := Real.one_le_exp (mul_nonneg hb X0)
  have h3 : 2 ≤ Real.exp X := by have := Real.add_one_le_exp X; linarith only [this, hX]
  have h4 : Real.exp ((a + b + 1) * X) = Real.exp (a * X) * Real.exp (b * X) * Real.exp X := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have h5 : 1 ≤ Real.exp (a * X) * Real.exp (b * X) := one_le_mul_of_one_le_of_one_le h1 h2
  rw [h4]
  nlinarith only [h1, h2, h3, h5]

theorem crude_mono {a b X : ℝ} (h : a ≤ b) (hX : 1 ≤ X) : Real.exp (a * X) ≤ Real.exp (b * X) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (zero_le_one.trans hX))

theorem crude_id (X : ℝ) : X ≤ Real.exp (1 * X) := by
  have := Real.add_one_le_exp (1 * X); linarith only [this]

variable {m k : ℕ} {F : FlagSignature m k}

/-- The exponents of the levels of a tower. -/
def crudeLevel (N : ℕ) (K : ℝ) : ℕ → ℝ
  | 0 => K + 1
  | s + 1 => (Real.exp 1 * ((N.factorial : ℝ) * 4 ^ N) + N * (crudeLevel N K s + 1)) + 1

theorem crudeLevel_nonneg (N : ℕ) {K : ℝ} (hK : 0 ≤ K) (s : ℕ) : 0 ≤ crudeLevel N K s := by
  induction s with
  | zero => simp only [crudeLevel]; linarith only [hK]
  | succ s ih => simp only [crudeLevel]; positivity

/-- The exponents of the vertical jets of the free logarithms, by the number of later nodes. They depend on
the depth of the flag and on the order only. -/
def crudeExponent (m N : ℕ) : ℕ → ℝ
  | 0 => 0
  | depth + 1 =>
    (crudeExponent m N depth + 2) + ((capCoreConst N * 4 +
      N * (((N.factorial : ℝ) * 4 ^ N + N * (crudeExponent m N depth + 1)) + 1)) + 1) +
      (∑ n ∈ Finset.range (m + 1), ((N : ℝ) + 2 * (crudeLevel N (crudeExponent m N depth) n + 3))) + 1

/-- Every vertical jet of a free logarithm on its own segment is at most exponential in the
logarithm. The exponent does not depend on the bounds of the column.
Source: `02-flags.tex:389–424,508–552`. -/
theorem freeColumn_crude_order (m N : ℕ) :
    0 ≤ crudeExponent m N m ∧ ∀ {k : ℕ} (F : FlagSignature m k) {C : ℝ}, 1 ≤ C → ∀ p : ℕ,
      ∃ floor : ℝ, 1 ≤ floor ∧ ∀ (P : FreePath F) (u : ℝ), FollowsFreeRules P →
        FreeColumn P u floor C p → ∀ l : Fin k,
          VJ N (Real.exp (crudeExponent m N m * P.referenceLog (F.freeNode l) u)) (freeTrace P u l)
            (nodeSegment P u (F.freeNode l)) := by
  have nonneg (depth : ℕ) : 0 ≤ crudeExponent m N depth := by
    induction depth with
    | zero => exact le_rfl
    | succ depth ih =>
      have a := capCoreConst_nonneg N
      have b : 0 ≤ ∑ n ∈ Finset.range (m + 1), ((N : ℝ) + 2 * (crudeLevel N (crudeExponent m N depth) n + 3)) :=
        Finset.sum_nonneg fun n _ => by have := crudeLevel_nonneg N ih n; positivity
      simp only [crudeExponent]
      positivity
  refine ⟨nonneg m, fun {k} F {C} hC p => ?_⟩
  obtain ⟨floorj, Kj, qj, onej, nonnegj, jets2⟩ := freeColumn_jets F hC p
  obtain ⟨close, slow⟩ := eventually_plog_div_le (4 * (8 + 1) ^ 2 * Kj + 1) qj (show (0 : ℝ) < 1 / 8 by norm_num)
  obtain ⟨floorc, onec, cap⟩ := capGap_crude hC p
  choose floort tower using fun n => tower_below nonnegj qj n
  have fs0 : 0 ≤ ∑ n ∈ Finset.range (m + 1), |floort n| := Finset.sum_nonneg fun n _ => abs_nonneg _
  let floor := 16 + floorj + floorc + |close| + ∑ n ∈ Finset.range (m + 1), |floort n|
  have floor16 : 16 ≤ floor := by dsimp only [floor]; linarith only [onej, onec, abs_nonneg close, fs0]
  suffices suffix : ∀ depth : ℕ, ∀ (P : FreePath F) (u : ℝ),
      FollowsFreeRules P → FreeColumn P u floor C p → ∀ l : Fin k, m - (F.freeNode l).val ≤ depth →
        VJ N (Real.exp (crudeExponent m N depth * P.referenceLog (F.freeNode l) u)) (freeTrace P u l)
          (nodeSegment P u (F.freeNode l)) from
    ⟨floor, by linarith only [floor16], fun P u rules column l => suffix m P u rules column l (Nat.sub_le _ _)⟩
  intro depth
  induction depth with
  | zero =>
    intro P u _ _ l deep
    exact (by have := (F.freeNode l).isLt; omega : False).elim
  | succ depth ih =>
    have nonneg₀ := nonneg depth
    simp only [crudeExponent]
    generalize crudeExponent m N depth = K₀ at *
    have older := ih
    let k₁ := (N.factorial : ℝ) * 4 ^ N + N * (K₀ + 1)
    let k₂ := capCoreConst N * 4 + N * (k₁ + 1)
    let c (n : ℕ) := (N : ℝ) + 2 * (crudeLevel N K₀ n + 3)
    have k₁0 : 0 ≤ k₁ := by positivity
    have k₂0 : 0 ≤ k₂ := by have := capCoreConst_nonneg N; positivity
    have c0 (n : ℕ) : 0 ≤ c n := by have := crudeLevel_nonneg N nonneg₀ n; positivity
    have cs0 : 0 ≤ ∑ n ∈ Finset.range (m + 1), c n := Finset.sum_nonneg fun n _ => c0 n
    let K := (K₀ + 2) + (k₂ + 1) + (∑ n ∈ Finset.range (m + 1), c n) + 1
    have K0 : 0 ≤ K := by dsimp only [K]; linarith only [nonneg₀, k₂0, cs0]
    change ∀ (P : FreePath F) (u : ℝ), FollowsFreeRules P → FreeColumn P u floor C p → ∀ l : Fin k,
      m - (F.freeNode l).val ≤ depth + 1 →
        VJ N (Real.exp (K * P.referenceLog (F.freeNode l) u)) (freeTrace P u l) (nodeSegment P u (F.freeNode l))
    intro P u rules column l deep
    have past := column.started
    have columnj : FreeColumn P u floorj C p :=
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
    set X := f (F.freeNode l) with hX
    have X1 : 1 ≤ X := f1 l
    by_cases previous : m - (F.freeNode l).val ≤ depth
    · exact (older P u rules column l previous).mono (crude_mono (by
        dsimp only [K]; linarith only [k₂0, cs0]) X1)
    have later (l' : Fin k) (h : F.freeNode l < F.freeNode l') :
        VJ N (Real.exp (K₀ * X)) (freeTrace P u l') (nodeSegment P u (F.freeNode l)) := by
      have all := older P u rules column l' (by
        have := Fin.lt_def.mp h
        have := (F.freeNode l').isLt
        omega)
      exact (VJ.restrict all (order l l' h.le)).mono
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (fmono l l' h) nonneg₀))
    obtain ⟨A, r, B, η, rule⟩ := id rules
    rcases rule l with ⟨last, terminal⟩ | ⟨next, adjacent, plain | capped⟩ |
      ⟨d, chain, child, dpos, head, tail, links, xpos, _, formula⟩
    · have shape : freeTrace P u l = vexp 1 u := by
        funext w
        simp only [freeTrace, vexp, Complex.ofReal_one, one_mul]
        exact (terminal _).1
      have value : X = Real.exp u := by
        have h := real l
        rw [shape] at h
        simp only [vexp, Complex.ofReal_one, one_mul, Complex.ofReal_zero, mul_zero, add_zero] at h
        rw [← Complex.ofReal_exp] at h
        exact (Complex.ofReal_injective h).symm
      rw [shape]
      refine (vexp_jets (S := N) 1 u _).mono ?_
      rw [abs_one, one_mul, ← value]
      exact (crude_id X).trans (crude_mono (by dsimp only [K]; linarith only [nonneg₀, k₂0, cs0]) X1)
    · obtain ⟨_, gapPositive, _, formula⟩ := plain
      set x₀ := Real.log (A.scale r (F.freeNode l)) - Real.log (A.scale r (F.freeNode next))
      have after : F.freeNode l < F.freeNode next := Fin.lt_def.mpr (by omega)
      have shape (w : ℝ) : freeTrace P u l w = freeTrace P u next w + vexp x₀ (u - P.anchor) w := by
        simp only [freeTrace, vexp]
        rw [formula]
        congr 3
        push_cast
        ring
      have value : X - f (F.freeNode next) = x₀ * Real.exp (u - P.anchor) := by
        have h := shape 0
        rw [real, real] at h
        simp only [vexp, Complex.ofReal_zero, mul_zero, add_zero] at h
        rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_add] at h
        have := Complex.ofReal_injective h
        linarith only [this]
      have increments : VJ N (Real.exp (1 * X)) (vexp x₀ (u - P.anchor)) (nodeSegment P u (F.freeNode l)) := by
        refine (vexp_jets (S := N) x₀ (u - P.anchor) _).mono ?_
        rw [abs_of_pos gapPositive, ← value]
        exact (by linarith only [f1 next] : X - f (F.freeNode next) ≤ X).trans (crude_id X)
      have sum := (later next after).add U increments (sm _ _) (vexp_smooth _ _ _)
      rw [show freeTrace P u l = fun w => freeTrace P u next w + vexp x₀ (u - P.anchor) w from funext shape]
      exact sum.mono ((crude_add nonneg₀ zero_le_one X1).trans
        (crude_mono (by dsimp only [K]; linarith only [k₂0, cs0]) X1))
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
      have jet1 : deriv (capFun x₀ P.anchor (η l) fc) u = P.rate (F.freeNode l) u - P.rate (F.freeNode next) u := by
        rw [near.deriv_eq]
        exact ((diff _ u).sub (diff _ u)).deriv
      have gapValue : f (F.freeNode l) - f (F.freeNode next) = capFun x₀ P.anchor (η l) fc u := realGap u past
      obtain ⟨bound1, _⟩ := column.gapJets l next adjacent
      have floorCap : floorc ≤ capFun x₀ P.anchor (η l) fc u := by
        rw [← gapValue]
        refine le_trans ?_ (column.gap l next after)
        dsimp only [floor]
        linarith only [onej, abs_nonneg close, fs0]
      have childSlow : (4 * (8 + 1) ^ 2 * Kj + 1) * plog qj (f (F.freeNode child)) ≤ 1 / 8 * f (F.freeNode child) := by
        apply slow
        refine le_trans ?_ (column.value child)
        dsimp only [floor]
        linarith only [onej, onec, le_abs_self close, fs0]
      have closeness := trace_close nonnegj (f1 child) (column.rate child) childSlow (div_pos (by norm_num) (Lpos child)) le_rfl
        (sm child _) (jets2 P u rules columnj child).1 (real child) (freeTrace_deriv_zero P rules past child)
      let G : ℝ → ℂ := fun w => -(f (F.freeNode child) : ℂ) + freeTrace P u child w
      have inside := order l child childAfter.le
      have Geq (w : ℝ) : G w = freeTrace P u child w - (f (F.freeNode child) : ℂ) := by simp only [G]; ring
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
      have Gjets : VJ N (Real.exp (K₀ * X)) G (nodeSegment P u (F.freeNode l)) :=
        (later child childAfter).const_add U (sm child _) _
      have capJets := cap (a := P.anchor) (ρ := 8 / L (F.freeNode l)) (G := G) x₀pos tuningPositive fcSmooth
        floorCap (L8 child) (by rw [jet1, ← gapValue]; exact bound1) short ((VSm.const _).add (sm child _))
        (fun w hw => by rw [Geq]; exact (closeness w (inside hw)).2.2.2.1.trans (by norm_num))
        (fun w hw => by
          have h := (closeness w (inside hw)).1
          rw [Geq, Complex.sub_re, Complex.ofReal_re]
          exact h)
        (fun w hw => by
          rw [Geq]
          refine (closeness w (inside hw)).2.2.1.trans ?_
          have : 0 ≤ L (F.freeNode child) * |w| := mul_nonneg (Lpos child).le (abs_nonneg w)
          change _ ≤ 2 * L (F.freeNode child) * |w|
          dsimp only [L] at *
          linarith only [this])
        N (Real.exp (K₀ * X)) (Real.exp_pos _).le Gjets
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
      have gapJets : VJ N (Real.exp ((k₂ + 1) * X))
          (fun w => freeTrace P u l w - freeTrace P u next w) (nodeSegment P u (F.freeNode l)) := by
        rw [show (fun w => freeTrace P u l w - freeTrace P u next w) = _ from funext shape]
        refine VJ.mono capJets ?_
        have lam : capLambda N (Real.exp (K₀ * X)) ≤ Real.exp (k₁ * X) := by
          unfold capLambda
          exact crude_absorb (by positivity) nonneg₀ X1 N
        have lam0 : 0 ≤ capLambda N (Real.exp (K₀ * X)) := zero_le_one.trans (capLambda_one_le N (Real.exp_pos _).le)
        have power := pow_le_pow_left₀ (by linarith only [lam0]) (add_le_add (le_refl (1 : ℝ)) lam) N
        have gX : f (F.freeNode l) - f (F.freeNode next) ≤ X := by linarith only [f1 next]
        have g0 : 0 ≤ f (F.freeNode l) - f (F.freeNode next) := by linarith only [g16 l next after]
        have cc := capCoreConst_nonneg N
        calc _ ≤ capCoreConst N * (4 * X) * (1 + Real.exp (k₁ * X)) ^ N :=
              mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [gX]) cc) power (by positivity) (by positivity)
          _ = X * (capCoreConst N * 4 * (1 + Real.exp (k₁ * X)) ^ N) := by ring
          _ ≤ Real.exp (1 * X) * Real.exp (k₂ * X) :=
              mul_le_mul (crude_id X) (crude_absorb (by positivity) k₁0 X1 N) (by positivity) (Real.exp_pos _).le
          _ = _ := by rw [← Real.exp_add]; ring_nf
      have sum := (later next after).add U gapJets (sm _ _) ((sm l _).sub (sm next _))
      rw [show freeTrace P u l = fun w => freeTrace P u next w + (freeTrace P u l w - freeTrace P u next w) from
        funext fun w => by ring]
      exact sum.mono ((crude_add nonneg₀ (by linarith only [k₂0]) X1).trans
        (crude_mono (by dsimp only [K]; linarith only [cs0]) X1))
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
      have value : X = T ^ 2 + x₀ * Real.exp (u - P.anchor) := by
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
      have Tf : T ^ 2 ≤ X := by linarith only [value, x0]
      have TX : T ≤ X := by nlinarith only [Tf, T32]
      have TL : T ≤ L (F.freeNode l) := by
        have h := column.rate l
        change X / 2 ≤ L (F.freeNode l) at h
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
        linarith only [single, le_abs_self (floort d), onej, onec, abs_nonneg close]
      have below := tower d (f1 child) towerFloor (div_pos (by norm_num) (Lpos l)) (sm child _)
        (VJ.restrict (jets2 P u rules columnj child).1 (order l child after.le)) (real child) short
      have doubled : VSm (fun w => 2 * freeTrace P u child w) (nodeSegment P u (F.freeNode l)) :=
        (sm child _).const_mul 2
      have two : (2 : ℝ) ≤ Real.exp X := by have := Real.add_one_le_exp X; linarith only [this, X1]
      have expOne : Real.exp 1 ≤ Real.exp X := Real.exp_le_exp.mpr X1
      have levels : ∀ s ≤ d, VJ N (Real.exp (crudeLevel N K₀ s * X))
          (fun w => (Complex.exp^[s]) (2 * freeTrace P u child w)) (nodeSegment P u (F.freeNode l)) := by
        intro s
        induction s with
        | zero =>
          intro _
          refine ((later child after).const_mul U (sm child _) 2).mono ?_
          rw [show ‖(2 : ℂ)‖ = 2 by norm_num, show crudeLevel N K₀ 0 = K₀ + 1 from rfl]
          have e : Real.exp ((K₀ + 1) * X) = Real.exp X * Real.exp (K₀ * X) := by rw [← Real.exp_add]; ring_nf
          rw [e]
          exact mul_le_mul_of_nonneg_right two (Real.exp_pos _).le
        | succ s ih =>
          intro hs
          have h := (ih (by omega)).cexp U (doubled.cexp_iterate s) (Real.exp_pos _).le (below s (by omega))
          have fn : (fun w => (Complex.exp^[s + 1]) (2 * freeTrace P u child w)) =
              fun w => Complex.exp ((Complex.exp^[s]) (2 * freeTrace P u child w)) := by
            funext w; exact Function.iterate_succ_apply' _ _ _
          rw [fn]
          refine h.mono ?_
          have size : Real.exp ((Real.exp^[s]) (2 * ft) + 1) ≤ Real.exp 1 * X := by
            rw [add_comm, Real.exp_add, ← Function.iterate_succ_apply' Real.exp s]
            exact mul_le_mul_of_nonneg_left ((exp_iterate_mono (2 * ft) hs).trans TX) (Real.exp_pos 1).le
          have c := crudeLevel_nonneg N nonneg₀ s
          have q : 0 ≤ (N.factorial : ℝ) * 4 ^ N * (1 + Real.exp (crudeLevel N K₀ s * X)) ^ N := by positivity
          calc _ ≤ Real.exp 1 * X * ((N.factorial : ℝ) * 4 ^ N * (1 + Real.exp (crudeLevel N K₀ s * X)) ^ N) :=
                mul_le_mul_of_nonneg_right size q
            _ = X * (Real.exp 1 * ((N.factorial : ℝ) * 4 ^ N) * (1 + Real.exp (crudeLevel N K₀ s * X)) ^ N) := by ring
            _ ≤ Real.exp (1 * X) * Real.exp ((Real.exp 1 * ((N.factorial : ℝ) * 4 ^ N) + N * (crudeLevel N K₀ s + 1)) * X) :=
                mul_le_mul (crude_id X) (crude_absorb (by positivity) c X1 N) (by positivity) (Real.exp_pos _).le
            _ = _ := by rw [← Real.exp_add]; simp only [crudeLevel]; ring_nf
      have top := levels d le_rfl
      have size : ∀ w ∈ nodeSegment P u (F.freeNode l), ‖(Complex.exp^[d]) (2 * freeTrace P u child w)‖ ≤ Real.exp (2 * X) := by
        intro w hw
        rw [cexp_iterate_pred dpos, Complex.norm_exp]
        have h := below (d - 1) (by omega) w hw
        have e1 : T = Real.exp ((Real.exp^[d - 1]) (2 * ft)) := rexp_iterate_pred dpos _
        calc _ ≤ Real.exp ((Real.exp^[d - 1]) (2 * ft) + 1) := Real.exp_le_exp.mpr h
          _ = Real.exp 1 * T := by rw [Real.exp_add, ← e1]; ring
          _ ≤ Real.exp X * Real.exp (1 * X) := mul_le_mul expOne (TX.trans (crude_id X)) (by linarith only [T32]) (Real.exp_pos _).le
          _ = _ := by rw [← Real.exp_add]; ring_nf
      have topSmooth : VSm (fun w => (Complex.exp^[d]) (2 * freeTrace P u child w)) (nodeSegment P u (F.freeNode l)) :=
        doubled.cexp_iterate d
      have square := top.mul U top topSmooth topSmooth size size (Real.exp_pos _).le (Real.exp_pos _).le
      have lv := crudeLevel_nonneg N nonneg₀ d
      have squareBound : 2 ^ N * ((Real.exp (crudeLevel N K₀ d * X) + Real.exp (2 * X)) *
          (Real.exp (crudeLevel N K₀ d * X) + Real.exp (2 * X))) ≤ Real.exp (c d * X) := by
        have h := crude_add lv (by norm_num : (0 : ℝ) ≤ 2) X1
        have hh := mul_self_le_mul_self (by positivity) h
        have pow : (2 : ℝ) ^ N ≤ Real.exp (N * X) := by
          rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) two N
        calc _ ≤ Real.exp (N * X) * (Real.exp ((crudeLevel N K₀ d + 2 + 1) * X) * Real.exp ((crudeLevel N K₀ d + 2 + 1) * X)) :=
              mul_le_mul pow hh (by positivity) (Real.exp_pos _).le
          _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; dsimp only [c]; ring_nf
      have increments : VJ N (Real.exp (1 * X)) (vexp x₀ (u - P.anchor)) (nodeSegment P u (F.freeNode l)) := by
        refine (vexp_jets (S := N) x₀ (u - P.anchor) _).mono ?_
        rw [abs_of_pos xpos]
        exact (by linarith only [value, sq_nonneg T] : x₀ * Real.exp (u - P.anchor) ≤ X).trans (crude_id X)
      have sum := (square.mono squareBound).add U increments (topSmooth.mul topSmooth) (vexp_smooth _ _ _)
      rw [show freeTrace P u l = fun w => (Complex.exp^[d]) (2 * freeTrace P u child w) *
        (Complex.exp^[d]) (2 * freeTrace P u child w) + vexp x₀ (u - P.anchor) w from
        funext fun w => by rw [shape w, sq]]
      refine sum.mono ((crude_add (c0 d) zero_le_one X1).trans (crude_mono ?_ X1))
      have single := Finset.single_le_sum (fun n _ => c0 n) dle
      dsimp only [K]; linarith only [single, nonneg₀, k₂0]

/-- Every vertical jet of a free logarithm on its own segment is at most exponential in the
logarithm. Source: `02-flags.tex:389–424,508–552`. -/
theorem freeColumn_crude (F : FlagSignature m k) {C : ℝ} (hC : 1 ≤ C) (p N : ℕ) :
    ∃ (floor K : ℝ), 1 ≤ floor ∧ 0 ≤ K ∧ ∀ (P : FreePath F) (u : ℝ), FollowsFreeRules P →
      FreeColumn P u floor C p → ∀ l : Fin k,
        VJ N (Real.exp (K * P.referenceLog (F.freeNode l) u)) (freeTrace P u l) (nodeSegment P u (F.freeNode l)) := by
  obtain ⟨nonneg, serve⟩ := freeColumn_crude_order m N
  obtain ⟨floor, one, bound⟩ := serve F hC p
  exact ⟨floor, _, one, nonneg, bound⟩

/-- The horizontal jets of an entire function are its vertical jets up to a unit. -/
theorem norm_horizontalJet_eq_vertical {g : ℂ → ℂ} (entire : AnalyticOnNhd ℂ g univ) (r : ℕ) (u v : ℝ) :
    ‖iteratedDeriv r (fun t : ℝ => g ((t : ℂ) + Complex.I * v)) u‖ =
      ‖iteratedDeriv r (fun w : ℝ => g ((u : ℂ) + Complex.I * w)) v‖ := by
  have horizontal : iteratedDeriv r (fun t : ℝ => g ((t : ℂ) + Complex.I * v)) u =
      iteratedDeriv r g ((u : ℂ) + Complex.I * v) := by
    have shift : AnalyticOnNhd ℂ (fun z => g (z + Complex.I * v)) univ := fun z _ =>
      (entire _ (mem_univ _)).comp (analyticAt_id.add analyticAt_const)
    have h := Hilbert16.ImplicitRoots.realJet_restrict isOpen_univ shift r (x := u) (mem_univ _)
    rw [realJet, ← iteratedDeriv_eq_iterate] at h
    rw [h, iteratedDeriv_comp_add_const]
  rw [horizontal]
  have vertical := norm_verticalJet_eq_complexJet isOpen_univ entire r (u := u) (v := v) (mem_univ _)
  rw [realJet, ← iteratedDeriv_eq_iterate] at vertical
  exact vertical.symm

#print axioms freeColumn_crude_order
#print axioms freeColumn_crude
#print axioms norm_horizontalJet_eq_vertical

end Hilbert16.CleanRoom
