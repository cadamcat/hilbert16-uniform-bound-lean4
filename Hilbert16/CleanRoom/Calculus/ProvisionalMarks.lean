import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.DependentColumnJets
import Hilbert16.CleanRoom.Calculus.PreparedExceptionalUniformModulus
import Hilbert16.CleanRoom.Calculus.PreparedFreeRealRate
import Hilbert16.CleanRoom.Calculus.TrialRealColumn
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCalc
/-! # Provisional marks of the free nodes

The contour construction reads the marks of a path only through its exceptional costs. On a ray with
real columns, the values of the free logarithms at the start are marks for which these costs are
paid uniformly, whatever the tunings of the capped nodes are.
Source: `02-flags.tex:289–336,409–493,793–835`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open Hilbert16.PackageProofs.PathEstimates (plog)
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- The same path with other marks. -/
def FreePath.withMarks (P : FreePath F) (mark : Fin m → Option ℝ)
    (positive : ∀ i x, mark i = some x → 0 < x) : FreePath F :=
  { P with uncappedAnchor := mark, uncapped_positive := positive }

/-- The value of a free logarithm at the start, continued to the anchor, marks its node. -/
def provisionalMark (P : FreePath F) (s : ℝ) (i : Fin m) : Option ℝ := by
  classical
  exact if i ∈ range F.freeNode ∧ 0 < P.referenceLog i s then
    some (P.referenceLog i s * Real.exp (P.anchor - s)) else none

theorem provisionalMark_positive (P : FreePath F) (s : ℝ) (i : Fin m) (x : ℝ)
    (h : provisionalMark P s i = some x) : 0 < x := by
  unfold provisionalMark at h
  split at h
  · rename_i good
    rw [← Option.some.inj h]
    exact mul_pos good.2 (Real.exp_pos _)
  · exact absurd h (by simp)

/-- The path with its provisional marks. -/
def FreePath.provisional (P : FreePath F) (s : ℝ) : FreePath F :=
  FreePath.withMarks P (provisionalMark P s) (provisionalMark_positive P s)

/-- A quantity which grows at least at its own rate gains the exponential of the time. -/
theorem exponential_growth {f : ℝ → ℝ} {s : ℝ} (smooth : Differentiable ℝ f)
    (rate : ∀ u, s < u → f u ≤ deriv f u) {u : ℝ} (after : s ≤ u) :
    f s * Real.exp (u - s) ≤ f u := by
  let h (t : ℝ) := f t * Real.exp (-t)
  have hd (t : ℝ) : HasDerivAt h (deriv f t * Real.exp (-t) + f t * (Real.exp (-t) * -1)) t :=
    (smooth t).hasDerivAt.mul ((hasDerivAt_neg t).exp)
  have mono : MonotoneOn h (Ici s) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici s)
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    have := mul_le_mul_of_nonneg_right (rate t ht) (Real.exp_pos (-t)).le
    linarith only [this]
  have le := mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr after) after
  have scaled := mul_le_mul_of_nonneg_right le (Real.exp_pos u).le
  have left : f s * Real.exp (-s) * Real.exp u = f s * Real.exp (u - s) := by
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  have right : f u * Real.exp (-u) * Real.exp u = f u := by
    rw [mul_assoc, ← Real.exp_add]; simp
  calc _ = _ := left.symm
    _ ≤ _ := scaled
    _ = _ := right

/-- A positive quantity whose logarithmic rate is at most a multiple of the rate of another one
gains at most the exponential of that multiple. -/
theorem relative_growth {g f : ℝ → ℝ} {s K : ℝ} (gs : Differentiable ℝ g) (fs : Differentiable ℝ f)
    (positive : ∀ u, s ≤ u → 0 < g u) (rate : ∀ u, s < u → deriv g u ≤ K * deriv f u * g u) {u : ℝ} (after : s ≤ u) :
    g u ≤ g s * Real.exp (K * (f u - f s)) := by
  let h (t : ℝ) := Real.log (g t) - K * f t
  have hd (t : ℝ) (ht : s ≤ t) : HasDerivAt h (deriv g t / g t - K * deriv f t) t :=
    ((gs t).hasDerivAt.log (positive t ht).ne').sub ((fs t).hasDerivAt.const_mul K)
  have anti : AntitoneOn h (Ici s) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici s)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Ici] at ht
    rw [(hd t (le_of_lt ht)).deriv]
    have := (div_le_iff₀ (positive t (le_of_lt ht))).mpr (rate t ht)
    linarith only [this]
  have le := anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr after) after
  have logs : Real.log (g u) ≤ Real.log (g s) + K * (f u - f s) := by
    dsimp only [h] at le
    linarith only [le]
  calc g u = Real.exp (Real.log (g u)) := (Real.exp_log (positive u after)).symm
    _ ≤ Real.exp (Real.log (g s) + K * (f u - f s)) := Real.exp_le_exp.mpr logs
    _ = _ := by rw [Real.exp_add, Real.exp_log (positive s le_rfl)]

theorem polylog_le_pow {x K : ℝ} (one : 1 ≤ x) (hK : 0 ≤ K) (p : ℕ) :
    K * x * plog p x ≤ K * x ^ (p + 1) := by
  have base : 0 ≤ 1 + Real.log x := by linarith only [Real.log_nonneg one]
  have le : 1 + Real.log x ≤ x := by linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le one)]
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ base le p) (mul_nonneg hK (zero_le_one.trans one))
  calc _ ≤ K * x * x ^ p := this
    _ = _ := by ring

/-- With provisional marks the exceptional costs are paid on the whole later ray by constants and
moduli of the flag and of the real columns. The tunings do not enter.
Source: `02-flags.tex:289–336,409–493,793–835`. -/
theorem provisional_exceptional (F : FlagSignature m k) {K anchorFloor M : ℝ} (hK : 1 ≤ K)
    (floorNonneg : 0 ≤ anchorFloor) (hM : 0 ≤ M) (p : ℕ) :
    ∃ (L : ℝ) (E : ℕ → VanishingModulus), 2 ≤ L ∧ ∀ (P : FreePath F) (s : ℝ), FollowsFreeRules P →
      P.start < s → -anchorFloor ≤ P.anchor → (∀ u, s < u → TrialColumn P u 2 K p) →
      (∀ u, s < u → ∀ i, |P.referenceBackground u i| ≤ M) → ∀ u, s < u → ∀ (j : Fin m) (pos : 0 < j.val),
        (∀ N : ℕ, Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ u) ≤
          L * (FreePath.provisional P s).enteringExceptional j +
            (E N).value u * P.scale j u / (1 + P.referenceLog j u) ^ N) ∧
        (L < (FreePath.provisional P s).enteringExceptional j →
          Real.exp ((FreePath.provisional P s).enteringExceptional j) * Real.exp (u - P.anchor) / L ≤
            P.rate ⟨j.val - 1, by omega⟩ u) := by
  classical
  let mass := 1 + ∑ i, ∑ j, |F.coefficient i j|
  have mass1 : 1 ≤ mass := by
    have : 0 ≤ ∑ i, ∑ j, |F.coefficient i j| := by positivity
    dsimp only [mass]; linarith only [this]
  let B := ((p : ℝ) + 1) * (K + 1) + ((p : ℝ) + 1) * (anchorFloor + 1) + 3 * K + ((p : ℝ) + 1) * (mass + M + 1)
  have p0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have B0 : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨E, pay⟩ := preparedExceptional_allPowers B0
  refine ⟨(p : ℝ) + 2, E, by linarith only [p0], ?_⟩
  intro P s rules started anchor columns background u past j pos
  let i : Fin m := ⟨j.val - 1, by omega⟩
  have ij : i < j := Fin.lt_def.mpr (by dsimp only [i]; omega)
  have step : j.val = i.val + 1 := by dsimp only [i]; omega
  let f := P.referenceLog j u
  have C := columns u past
  have f1 : 1 ≤ f := by have := C.column.value j; dsimp only [f]; linarith only [this]
  have clock (t : ℝ) (ht : s < t) (l : Fin m) : Real.exp t ≤ P.referenceLog l t := by
    rw [← P.smallest_log t (started.trans ht)]
    rcases (Fin.le_def.mpr (by have := P.smallest_last; have := l.isLt; omega) : l ≤ P.smallestNode).lt_or_eq with
      strict | same
    · linarith only [(columns t ht).column.gap l _ strict]
    · rw [same]
  have power := pay
  suffices claims : Real.log (2 + P.rate i u) ≤ ((p : ℝ) + 2) * (FreePath.provisional P s).enteringExceptional j + B * f ∧
      ((p : ℝ) + 2 < (FreePath.provisional P s).enteringExceptional j →
        Real.exp ((FreePath.provisional P s).enteringExceptional j) * Real.exp (u - P.anchor) / ((p : ℝ) + 2) ≤
          P.rate i u) by
    refine ⟨fun N => claims.1.trans (add_le_add le_rfl ?_), claims.2⟩
    exact pay N u f f1 (clock u past j)
  have entering : (FreePath.provisional P s).enteringExceptional j = (FreePath.provisional P s).exceptional i := by
    unfold FreePath.enteringExceptional
    rw [dif_pos pos]
  rw [entering]
  have rateOne : 0 ≤ P.rate i u := by linarith only [C.speed i]
  by_cases free : i ∈ range F.freeNode
  · -- a free node
    have cont (l : Fin m) : Continuous (P.referenceLog l) := (P.referenceLog_smooth l).continuous
    have diff (l : Fin m) : Differentiable ℝ (P.referenceLog l) := (P.referenceLog_smooth l).differentiable (by simp)
    have atStart {g : ℝ → ℝ} {c : ℝ} (gc : Continuous g) (bound : ∀ t, s < t → c ≤ g t) : c ≤ g s :=
      closure_minimal (fun t ht => bound t ht) (isClosed_le continuous_const gc)
        (show s ∈ closure (Ioi s) by simp only [closure_Ioi, mem_Ici]; exact le_rfl)
    have start2 (l : Fin m) : 2 ≤ P.referenceLog l s := atStart (cont l) fun t ht => (columns t ht).column.value l
    have startGap : 2 ≤ P.referenceLog i s - P.referenceLog j s :=
      atStart ((cont i).sub (cont j)) fun t ht => (columns t ht).column.gap i j ij
    have mark : (FreePath.provisional P s).exceptional i =
        Real.log (2 + P.referenceLog i s * Real.exp (P.anchor - s)) := by
      have eq : (FreePath.provisional P s).uncappedAnchor i =
          some (P.referenceLog i s * Real.exp (P.anchor - s)) := by
        change provisionalMark P s i = _
        unfold provisionalMark
        rw [ite_eq_left ⟨free, by linarith only [start2 i]⟩]
      unfold FreePath.exceptional
      rw [eq]
    rw [mark]
    set x := P.referenceLog i s * Real.exp (P.anchor - s) with hx
    have xpos : 0 < x := mul_pos (by linarith only [start2 i]) (Real.exp_pos _)
    obtain ⟨l, hl⟩ := free
    have grow : P.referenceLog i s * Real.exp (u - s) ≤ P.referenceLog i u := by
      refine exponential_growth (diff i) (fun t ht => ?_) past.le
      have T := columns t ht
      have h := FreePath.freeRate_ge_referenceLog P rules (started.trans ht)
        (fun l => ⟨by linarith only [T.column.value (F.freeNode l)], by linarith only [T.speed (F.freeNode l)]⟩)
        (fun l l' o => T.column.order _ _ o) l
      rw [hl] at h
      exact h
    have own : P.referenceLog i u ≤ P.rate i u := by
      have h := FreePath.freeRate_ge_referenceLog P rules (started.trans past)
        (fun l => ⟨by linarith only [C.column.value (F.freeNode l)], by linarith only [C.speed (F.freeNode l)]⟩)
        (fun l l' o => C.column.order _ _ o) l
      rw [hl] at h
      exact h
    constructor
    · have gap : P.referenceLog i u - P.referenceLog j u ≤
          (P.referenceLog i s - P.referenceLog j s) * Real.exp (K * (P.referenceLog j u - P.referenceLog j s)) := by
        refine relative_growth (g := fun t => P.referenceLog i t - P.referenceLog j t) ((diff i).sub (diff j))
          (diff j) (fun t ht => ?_) (fun t ht => ?_) past.le
        · rcases ht.lt_or_eq with strict | same
          · linarith only [(columns t strict).column.gap i j ij]
          · rw [← same]; linarith only [startGap]
        · have T := columns t ht
          have h := T.adjacent_speed i (by omega)
          have jj : (⟨i.val + 1, by omega⟩ : Fin m) = j := Fin.ext step.symm
          rw [jj] at h
          have g0 : 0 < P.referenceLog i t - P.referenceLog j t := by linarith only [T.column.gap i j ij]
          rw [deriv_fun_sub ((diff i) t) ((diff j) t)]
          exact (div_le_iff₀ g0).mp h
      have fs := start2 j
      have small : (P.referenceLog i s - P.referenceLog j s) * Real.exp (K * (P.referenceLog j u - P.referenceLog j s)) ≤
          P.referenceLog i s * Real.exp (K * f) := by
        have e : Real.exp (K * (P.referenceLog j u - P.referenceLog j s)) ≤ Real.exp (K * f) := by
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hK)
          dsimp only [f]; linarith only [fs]
        exact mul_le_mul (by linarith only [fs]) e (Real.exp_pos _).le (by linarith only [start2 i])
      have fe : f ≤ P.referenceLog i s * Real.exp (K * f) := by
        have e1 : f ≤ Real.exp (K * f) := by
          have h1 := Real.add_one_le_exp (K * f)
          have h2 : f ≤ K * f := le_mul_of_one_le_left (zero_le_one.trans f1) hK
          linarith only [h1, h2]
        exact e1.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith only [start2 i]))
      have top : P.referenceLog i u ≤ 2 * (P.referenceLog i s * Real.exp (K * f)) := by
        dsimp only [f] at fe small ⊢; linarith only [gap, small, fe]
      have fi1 : 1 ≤ P.referenceLog i u := by linarith only [C.column.value i]
      have fiPos := zero_lt_one.trans_le fi1
      have rate : 2 + P.rate i u ≤ 3 * K * P.referenceLog i u ^ (p + 1) := by
        have h := (C.rate_upper i).trans (polylog_le_pow fi1 (zero_le_one.trans hK) p)
        have h1 : 1 ≤ K * P.referenceLog i u ^ (p + 1) :=
          one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ fi1)
        linarith only [h, h1]
      have logs : Real.log (2 + P.rate i u) ≤ Real.log (3 * K) + ((p : ℝ) + 1) * Real.log (P.referenceLog i u) := by
        refine (Real.log_le_log (by linarith only [rateOne]) rate).trans (le_of_eq ?_)
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast; ring
      have startPos : 0 < P.referenceLog i s := by linarith only [start2 i]
      have log1 : Real.log (P.referenceLog i u) ≤ Real.log 2 + (Real.log (P.referenceLog i s) + K * f) := by
        refine (Real.log_le_log fiPos top).trans (le_of_eq ?_)
        rw [Real.log_mul two_ne_zero (by positivity), Real.log_mul startPos.ne' (Real.exp_pos _).ne', Real.log_exp]
      have logx : Real.log (P.referenceLog i s) ≤ Real.log (2 + x) + (s - P.anchor) := by
        have e : Real.log x = Real.log (P.referenceLog i s) + (P.anchor - s) := by
          rw [hx, Real.log_mul startPos.ne' (Real.exp_pos _).ne', Real.log_exp]
        have := Real.log_le_log xpos (by linarith only : x ≤ 2 + x)
        linarith only [this, e]
      have time : s - P.anchor ≤ f + anchorFloor := by
        have h1 := Real.add_one_le_exp u
        have h2 := clock u past j
        dsimp only [f]; linarith only [h1, h2, past, anchor]
      have log2 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9; linarith only [this]
      have logK : Real.log (3 * K) ≤ 3 * K := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 * K by positivity); linarith only [this]
      have E0 : 0 ≤ Real.log (2 + x) := Real.log_nonneg (by linarith only [xpos])
      have total : ((p : ℝ) + 1) * Real.log (P.referenceLog i u) ≤
          ((p : ℝ) + 1) * (Real.log (2 + x) + ((K + 1) * f + (anchorFloor + 1))) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith only [p0])
        linarith only [log1, logx, time, log2]
      have rest : ((p : ℝ) + 1) * (anchorFloor + 1) + 3 * K ≤ (((p : ℝ) + 1) * (anchorFloor + 1) + 3 * K) * f :=
        le_mul_of_one_le_right (by positivity) f1
      have extra : 0 ≤ (((p : ℝ) + 1) * (mass + M + 1)) * f := by
        have := zero_le_one.trans f1; positivity
      dsimp only [B]
      nlinarith only [logs, total, rest, extra, logK, E0]
    · intro large
      have x2 : 2 ≤ x := by
        have h : 2 < Real.log (2 + x) := by linarith only [large, p0]
        have h' := (Real.lt_log_iff_exp_lt (by linarith only [xpos])).mp h
        have := Real.add_one_le_exp (2 : ℝ)
        have e2 : 4 ≤ Real.exp 2 := by
          have h1 := Real.add_one_le_exp (1 : ℝ)
          have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith only [h1, h3]
        linarith only [h', e2]
      rw [Real.exp_log (by linarith only [xpos])]
      have e : x * Real.exp (u - P.anchor) = P.referenceLog i s * Real.exp (u - s) := by
        rw [hx, mul_assoc, ← Real.exp_add]; ring_nf
      have half : (2 + x) * Real.exp (u - P.anchor) ≤ 2 * (P.referenceLog i s * Real.exp (u - s)) := by
        rw [← e]
        have := mul_le_mul_of_nonneg_right (show 2 + x ≤ 2 * x by linarith only [x2]) (Real.exp_pos (u - P.anchor)).le
        linarith only [this]
      rw [div_le_iff₀ (by linarith only [p0])]
      have r0 : 0 ≤ P.rate i u := rateOne
      nlinarith only [half, grow, own, mul_nonneg p0 r0]
  · -- a dependent node has the size of its leading child
    have mark : (FreePath.provisional P s).exceptional i = 1 := by
      have eq : (FreePath.provisional P s).uncappedAnchor i = none := by
        change provisionalMark P s i = _
        unfold provisionalMark
        rw [ite_eq_right (fun h => free h.1)]
      unfold FreePath.exceptional
      rw [eq]
    rw [mark]
    refine ⟨?_, fun large => absurd large (by linarith only [p0])⟩
    obtain ⟨c, later, _, previous⟩ := F.leading i free
    have row : P.referenceLog i u ≤ (mass + M) * Real.exp f := by
      rw [P.dependent_agreement i u (started.trans past) free]
      have term (l : Fin m) : F.coefficient i l * Real.exp (P.referenceLog l u) ≤ |F.coefficient i l| * Real.exp f := by
        by_cases early : l < j
        · have zero : F.coefficient i l = 0 := previous l (Fin.lt_def.mpr (by
            have := Fin.lt_def.mp early; have := Fin.lt_def.mp later; omega))
          rw [zero]; simp
        · have le : P.referenceLog l u ≤ f := by
            rcases (not_lt.mp early).lt_or_eq with strict | same
            · linarith only [C.column.gap j l strict]
            · rw [← same]
          exact mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr le) (Real.exp_pos _).le (abs_nonneg _)
      have sum : ∑ l, F.coefficient i l * Real.exp (P.referenceLog l u) ≤ mass * Real.exp f := calc
        _ ≤ ∑ l, |F.coefficient i l| * Real.exp f := Finset.sum_le_sum fun l _ => term l
        _ = (∑ l, |F.coefficient i l|) * Real.exp f := by rw [Finset.sum_mul]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          have := Finset.single_le_sum (f := fun j => ∑ l, |F.coefficient j l|)
            (fun j _ => Finset.sum_nonneg fun l _ => abs_nonneg (F.coefficient j l)) (Finset.mem_univ i)
          dsimp only [mass]; linarith only [this]
      have bg := (le_abs_self _).trans (background u past i)
      have e1 : 1 ≤ Real.exp f := Real.one_le_exp (zero_le_one.trans f1)
      have := le_mul_of_one_le_right hM e1
      linarith only [sum, bg, this]
    have fi1 : 1 ≤ P.referenceLog i u := by linarith only [C.column.value i]
    have rate : 2 + P.rate i u ≤ 3 * K * P.referenceLog i u ^ (p + 1) := by
      have h := (C.rate_upper i).trans (polylog_le_pow fi1 (zero_le_one.trans hK) p)
      have h1 : 1 ≤ K * P.referenceLog i u ^ (p + 1) :=
        one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ fi1)
      linarith only [h, h1]
    have logs : Real.log (2 + P.rate i u) ≤ Real.log (3 * K) + ((p : ℝ) + 1) * Real.log (P.referenceLog i u) := by
      refine (Real.log_le_log (by linarith only [rateOne]) rate).trans (le_of_eq ?_)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    have mm : 0 < mass + M := by linarith only [mass1, hM]
    have log1 : Real.log (P.referenceLog i u) ≤ (mass + M) + f := by
      refine (Real.log_le_log (zero_lt_one.trans_le fi1) row).trans ?_
      rw [Real.log_mul mm.ne' (Real.exp_pos _).ne', Real.log_exp]
      have := Real.log_le_sub_one_of_pos mm
      linarith only [this]
    have logK : Real.log (3 * K) ≤ 3 * K := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 * K by positivity); linarith only [this]
    have total := mul_le_mul_of_nonneg_left log1 (show 0 ≤ (p : ℝ) + 1 by linarith only [p0])
    have rest : 3 * K + ((p : ℝ) + 1) * (mass + M) ≤ (3 * K + ((p : ℝ) + 1) * (mass + M)) * f :=
      le_mul_of_one_le_right (by positivity) f1
    have extra : 0 ≤ (((p : ℝ) + 1) * (K + 1) + ((p : ℝ) + 1) * (anchorFloor + 1)) * f := by
      have := zero_le_one.trans f1; positivity
    dsimp only [B]
    nlinarith only [logs, total, rest, extra, logK, p0]

#print axioms provisional_exceptional

end Hilbert16.CleanRoom
