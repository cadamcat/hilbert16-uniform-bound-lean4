import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableComposition
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFieldAt
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalArray
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableSlowBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableSlowPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateStable.Arrays
import Hilbert16.OneRateStable.Composition
import Hilbert16.OneRateStable.Pending.PartialDerivAnalytic
import Hilbert16.OneRateStable.Pending.StableArgsAnalytic
import Hilbert16.OneRateStable.Recursion
import Hilbert16.OneRateStable.TaylorCoeff
/-!
# Analyticity of the stable coefficients and Cauchy bounds of the forcing

All coefficients are analytic on the full slow room of the field. The state
Taylor coefficients of the field at zero obey Cauchy's estimate on the state
disk of half the state radius.
-/

noncomputable section

namespace Hilbert16.OneRateStable

open Set Finset Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The slow room of the field: the full time slack and parameter box. -/
abbrev fieldRoom (S : StableSpec) : Set (StableSlowPoint S) :=
  stableSlowBox S S.timeSlack S.parameterRadius

theorem isOpen_stableSlowBox (S : StableSpec) (tr pr : ℝ) : IsOpen (stableSlowBox S tr pr) := by
  have h1 : IsOpen {x : StableSlowPoint S | ∃ t ∈ Icc (0 : ℝ) 1, ‖x.1 - (t : ℂ)‖ < tr} := by
    have hEq : {x : StableSlowPoint S | ∃ t ∈ Icc (0 : ℝ) 1, ‖x.1 - (t : ℂ)‖ < tr} =
        ⋃ t ∈ Icc (0 : ℝ) 1, Prod.fst ⁻¹' ball (t : ℂ) tr := by
      ext x
      simp [mem_ball, dist_eq_norm]
    rw [hEq]
    exact isOpen_biUnion fun t _ => isOpen_ball.preimage continuous_fst
  have h2 : IsOpen {x : StableSlowPoint S | ‖x.2 - complexify S.parameterCenter‖ < pr} :=
    isOpen_lt ((continuous_snd.sub continuous_const).norm) continuous_const
  exact h1.inter h2

/-- The slow room together with the state disk. -/
def fieldStateRoom (S : StableSpec) : Set (StableSlowPoint S × ℂ) :=
  {y | y.1 ∈ fieldRoom S ∧ ‖y.2‖ < S.stateRadius}

theorem isOpen_fieldStateRoom (S : StableSpec) : IsOpen (fieldStateRoom S) :=
  ((isOpen_stableSlowBox S _ _).preimage continuous_fst).inter
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)

theorem analyticOnNhd_stableField (S : StableSpec) :
    AnalyticOnNhd ℂ (fun y : StableSlowPoint S × ℂ => stableFieldAt S y.1 y.2)
      (fieldStateRoom S) := by
  intro y hy
  have hmem : Fin.append (Fin.append (fun _ : Fin 1 => y.1.1) (fun _ : Fin 1 => y.2)) y.1.2 ∈
      S.field.domain := S.larger_room _ _ _ hy.1.1 hy.2 hy.1.2
  exact (S.field.analytic _ hmem).comp (f := fun y : StableSlowPoint S × ℂ =>
      Fin.append (Fin.append (fun _ : Fin 1 => y.1.1) (fun _ : Fin 1 => y.2)) y.1.2)
    (analyticOnNhd_stableArgs (n := S.ordinaryDimension) (fieldStateRoom S) y hy)

theorem fieldRoom_subset (S : StableSpec) :
    fieldRoom S ⊆ {x | (x, (0 : ℂ)) ∈ fieldStateRoom S} :=
  fun _ hx => ⟨hx, by simpa using S.stateRadius_positive⟩

theorem analyticOnNhd_fieldCoeff (S : StableSpec) (d r : ℕ) :
    AnalyticOnNhd ℂ (fieldCoeff S d r) (fieldRoom S) := by
  have h := analyticOnNhd_iteratedDeriv_snd (isOpen_fieldStateRoom S)
    (analyticOnNhd_stableField S) (r + d)
  intro x hx
  exact (h x (fieldRoom_subset S hx)).div_const

theorem analyticOnNhd_pow2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    {T : ℕ → ℕ → E → ℂ} (r : ℕ) :
    ∀ {j m : ℕ}, (∀ a p, a ≤ j → p ≤ m → AnalyticOnNhd ℂ (T a p) U) →
      AnalyticOnNhd ℂ (fun x => pow2 (fun a p => T a p x) r j m) U := by
  induction r with
  | zero => intro j m _; exact analyticOnNhd_const
  | succ r ih =>
    intro j m h
    simp only [pow2_succ, conv2]
    refine Finset.analyticOnNhd_fun_sum _ fun p hp => Finset.analyticOnNhd_fun_sum _
      fun q hq => ?_
    obtain ⟨hp1, hp2⟩ := le_of_mem_antidiagonal hp
    obtain ⟨hq1, hq2⟩ := le_of_mem_antidiagonal hq
    exact (h _ _ hp1 hq1).mul (ih fun a b ha hb => h a b (ha.trans hp2) (hb.trans hq2))

theorem analyticOnNhd_stableComposition (S : StableSpec) {T : StableFormalArray S}
    {d j m : ℕ} (h : ∀ a p, a ≤ j → p ≤ m → AnalyticOnNhd ℂ (T a p) (fieldRoom S)) :
    AnalyticOnNhd ℂ (fun x => stableComposition S T d j m x) (fieldRoom S) := by
  have heq : (fun x => stableComposition S T d j m x) = fun x =>
      ∑ r ∈ range (j + m + 1), fieldCoeff S d r x * pow2 (pointArray T x) r j m :=
    funext fun x => stableComposition_eq S T d j m x
  rw [heq]
  exact Finset.analyticOnNhd_fun_sum _ fun r _ =>
    (analyticOnNhd_fieldCoeff S d r).mul (analyticOnNhd_pow2 (T := T) r h)

theorem analyticOnNhd_stableTransform (S : StableSpec) :
    ∀ j m, AnalyticOnNhd ℂ (stableTransform S j m) (fieldRoom S) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro m
  cases j with
  | zero =>
    have : stableTransform S 0 m = fun _ => if m = 1 then 1 else 0 :=
      funext fun x => stableTransform_zero S m x
    rw [this]
    exact analyticOnNhd_const
  | succ j =>
    by_cases hm : m = 1
    · subst hm
      have : stableTransform S (j + 1) 1 = fun _ => 0 :=
        funext fun x => by rw [stableTransform_linear]; simp
      rw [this]
      exact analyticOnNhd_const
    · have heq : stableTransform S (j + 1) m = fun x =>
          (deriv (fun s => stableTransform S j m (s, x.2)) x.1 +
            (m : ℂ) * ∑ r ∈ range (j + 1), stableSlope S r x * stableTransform S (j - r) m x -
              stableComposition S (stableTransform S) 0 j m x) / ((m : ℂ) - 1) :=
        funext fun x => stableTransform_succ_of_ne j hm x
      rw [heq]
      have hlow : ∀ a p, a ≤ j → AnalyticOnNhd ℂ (stableTransform S a p) (fieldRoom S) :=
        fun a p ha => ih a (by omega) p
      have hd := analyticOnNhd_deriv_fst (isOpen_stableSlowBox S _ _) (hlow j m le_rfl)
      have hslope : ∀ r ≤ j, AnalyticOnNhd ℂ (stableSlope S r) (fieldRoom S) :=
        fun r hr => analyticOnNhd_stableComposition S (fun a p ha _ => hlow a p (ha.trans hr))
      have hs : AnalyticOnNhd ℂ (fun x => ∑ r ∈ range (j + 1),
          stableSlope S r x * stableTransform S (j - r) m x) (fieldRoom S) :=
        Finset.analyticOnNhd_fun_sum _ fun r hr =>
          (hslope r (Nat.lt_succ_iff.mp (mem_range.mp hr))).mul (hlow _ _ (Nat.sub_le j r))
      have hc := analyticOnNhd_stableComposition S (T := stableTransform S) (d := 0) (j := j)
        (m := m) (fun a p ha _ => hlow a p ha)
      exact fun x hx => (((hd x hx).add (analyticAt_const.mul (hs x hx))).sub
        (hc x hx)).div_const

theorem analyticOnNhd_stableSlope (S : StableSpec) (r : ℕ) :
    AnalyticOnNhd ℂ (stableSlope S r) (fieldRoom S) :=
  analyticOnNhd_stableComposition S (fun a p _ _ => analyticOnNhd_stableTransform S a p)

/-- Cauchy's estimate for the state Taylor coefficients of the field. -/
theorem norm_fieldCoeff_le (S : StableSpec) {x : StableSlowPoint S} (hx : x ∈ fieldRoom S)
    (d r : ℕ) :
    ‖fieldCoeff S d r x‖ ≤ ((r + d).factorial / r.factorial : ℝ) * S.field.bound /
      (S.stateRadius / 2) ^ (r + d) := by
  have hR := S.stateRadius_positive
  have hR' : 0 < S.stateRadius / 2 := by linarith
  have hdiff : DifferentiableOn ℂ (stableFieldAt S x) (ball 0 S.stateRadius) := by
    intro v hv
    have hv' : (x, v) ∈ fieldStateRoom S := ⟨hx, by simpa using hv⟩
    have ha : AnalyticAt ℂ (fun v => stableFieldAt S x v) v :=
      (analyticOnNhd_stableField S (x, v) hv').comp (analyticAt_const.prod analyticAt_id)
    exact ha.differentiableAt.differentiableWithinAt
  have hdc : DiffContOnCl ℂ (stableFieldAt S x) (ball 0 (S.stateRadius / 2)) :=
    hdiff.diffContOnCl_ball (closedBall_subset_ball (by linarith))
  have hC : ∀ z ∈ sphere (0 : ℂ) (S.stateRadius / 2), ‖stableFieldAt S x z‖ ≤ S.field.bound := by
    intro z hz
    have hz' : ‖z‖ < S.stateRadius := by
      rw [mem_sphere_zero_iff_norm] at hz
      linarith
    exact S.field.bounded _ (S.larger_room _ _ _ hx.1 hz' hx.2)
  have h := norm_iteratedDeriv_le_of_sphere_bound (r + d) hR' hdc hC
  have hfact : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  unfold fieldCoeff
  rw [norm_div, Complex.norm_natCast]
  calc ‖iteratedDeriv (r + d) (stableFieldAt S x) 0‖ / (r.factorial : ℝ)
      ≤ ((r + d).factorial * S.field.bound / (S.stateRadius / 2) ^ (r + d)) /
          (r.factorial : ℝ) := div_le_div_of_nonneg_right h hfact.le
    _ = _ := by ring

theorem norm_fieldCoeff_zero_le (S : StableSpec) {x : StableSlowPoint S}
    (hx : x ∈ fieldRoom S) (r : ℕ) :
    ‖fieldCoeff S 0 r x‖ ≤ S.field.bound / (S.stateRadius / 2) ^ r := by
  have h := norm_fieldCoeff_le S hx 0 r
  have hfact : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  simpa [div_self hfact] using h

theorem norm_fieldCoeff_one_le (S : StableSpec) {x : StableSlowPoint S}
    (hx : x ∈ fieldRoom S) (r : ℕ) :
    ‖fieldCoeff S 1 r x‖ ≤ (r + 1) * S.field.bound / (S.stateRadius / 2) ^ (r + 1) := by
  have h := norm_fieldCoeff_le S hx 1 r
  have hfact : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hq : ((r + 1).factorial / r.factorial : ℝ) = r + 1 := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rwa [hq] at h

end Hilbert16.OneRateStable
