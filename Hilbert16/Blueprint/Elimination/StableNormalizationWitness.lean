import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableComposition
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFieldAt
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalArray
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalEquations
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalPolynomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableSlowBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableSlowPoint
import Hilbert16.Blueprint.Elimination.StableNormalizationWitnessGoal
import Hilbert16.Blueprint.PrimitiveModels
noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def zeroStableTransform {S : StableSpec} : StableFormalArray S :=
  fun j m _ => if j = 0 ∧ m = 1 then 1 else 0

def zeroStableSlope {S : StableSpec} : ℕ → StableSlowPoint S → ℂ :=
  fun _ _ => 0

def zeroStableMajorant (_j m : ℕ) : ℝ := if m = 1 then 1 else 0

lemma stableComposition_eq_zero {S : StableSpec}
    (hfield : ∀ x v, stableFieldAt S x v = 0)
    (T : StableFormalArray S) (d j m : ℕ) (x : StableSlowPoint S) :
    stableComposition S T d j m x = 0 := by
  have hfun : stableFieldAt S x = (fun _ => (0 : ℂ)) := funext (hfield x)
  simp [stableComposition, hfun]

lemma stableSlowBox_timeSlice_isOpen {S : StableSpec} (timeRadius parameterRadius : ℝ)
    (η : ComplexSpace S.ordinaryDimension) :
    IsOpen {s : ℂ | (s, η) ∈ stableSlowBox S timeRadius parameterRadius} := by
  by_cases hparam : ‖η - complexify S.parameterCenter‖ < parameterRadius
  · have htime : IsOpen
        (⋃ t : {r : ℝ // r ∈ Icc (0 : ℝ) 1}, Metric.ball (t.val : ℂ) timeRadius) :=
      isOpen_iUnion fun _ => Metric.isOpen_ball
    have hEq : {s : ℂ | (s, η) ∈ stableSlowBox S timeRadius parameterRadius} =
        ⋃ t : {r : ℝ // r ∈ Icc (0 : ℝ) 1}, Metric.ball (t.val : ℂ) timeRadius := by
      ext s
      simp [stableSlowBox, hparam, Metric.mem_ball, dist_eq_norm]
    rw [hEq]
    exact htime
  · have hEq : {s : ℂ | (s, η) ∈ stableSlowBox S timeRadius parameterRadius} = ∅ := by
      ext s
      simp [stableSlowBox, hparam]
    rw [hEq]
    exact isOpen_empty

lemma deriv_eq_zero_of_locally_zero {U : Set ℂ} {f : ℂ → ℂ} {x : ℂ}
    (hopen : IsOpen U) (hx : x ∈ U) (hf : ∀ y ∈ U, f y = 0) : deriv f x = 0 := by
  have heq : f =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact hf y hy
  have hconst : HasDerivAt (fun _ : ℂ => (0 : ℂ)) 0 x := hasDerivAt_const x 0
  exact (hconst.congr_of_eventuallyEq heq).deriv

lemma zeroStableEquations_unique {S : StableSpec}
    (hfield : ∀ x v, stableFieldAt S x v = 0)
    (timeRadius parameterRadius : ℝ) (T : StableFormalArray S)
    (b : ℕ → StableSlowPoint S → ℂ)
    (hE : StableFormalEquations S
      (stableSlowBox S timeRadius parameterRadius) T b) :
    ∀ j m x, x ∈ stableSlowBox S timeRadius parameterRadius →
      T j m x = zeroStableTransform j m x ∧ b j x = zeroStableSlope j x := by
  let U := stableSlowBox S timeRadius parameterRadius
  have hb : ∀ j x, x ∈ U → b j x = 0 := by
    intro j x hx
    rw [hE.slope j x hx]
    exact stableComposition_eq_zero hfield T 1 j 0 x
  have hT : ∀ j m x, x ∈ U → T j m x = zeroStableTransform j m x := by
    intro j
    induction j with
    | zero =>
      intro m x hx
      simpa [zeroStableTransform] using hE.at_zero m x hx
    | succ j ih =>
      intro m x hx
      by_cases hm : m = 1
      · subst m
        have hlin := hE.linear (Nat.succ j) x hx
        simpa [zeroStableTransform] using hlin
      · let V : Set ℂ := {s | (s, x.2) ∈ U}
        have hopen : IsOpen V := by
          dsimp [V, U]
          exact stableSlowBox_timeSlice_isOpen timeRadius parameterRadius x.2
        have hxV : x.1 ∈ V := hx
        have hprev : ∀ s ∈ V, T j m (s, x.2) = 0 := by
          intro s hs
          have hs' : (s, x.2) ∈ U := hs
          have h := ih m (s, x.2) hs'
          simpa [zeroStableTransform, hm] using h
        have hderiv : deriv (fun s => T j m (s, x.2)) x.1 = 0 :=
          deriv_eq_zero_of_locally_zero hopen hxV hprev
        have hbzero : ∀ r, b r x = 0 := fun r => hb r x hx
        have hcomp : stableComposition S T 0 j m x = 0 :=
          stableComposition_eq_zero hfield T 0 j m x
        have hconj := hE.conjugacy (Nat.succ j) m x hx
        simp [hderiv, hbzero, hcomp] at hconj
        have heq : (m : ℂ) * T (Nat.succ j) m x = T (Nat.succ j) m x := by
          apply neg_injective
          simpa using hconj
        have hmcast : (m : ℂ) ≠ 1 := by exact_mod_cast hm
        have hmul : ((m : ℂ) - 1) * T (Nat.succ j) m x = 0 := by
          calc
            ((m : ℂ) - 1) * T (Nat.succ j) m x =
                (m : ℂ) * T (Nat.succ j) m x - T (Nat.succ j) m x := by ring
            _ = 0 := by rw [heq]; simp
        have hcoef : (m : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hmcast
        have hz : T (Nat.succ j) m x = 0 := (mul_eq_zero.mp hmul).resolve_left hcoef
        simpa [zeroStableTransform, hm] using hz
  intro j m x hx
  exact ⟨hT j m x hx, by simp [hb j x hx, zeroStableSlope]⟩

theorem zero_stable_normalization_proof : ZeroStableNormalizationStatement := by
  intro S hfield
  let timeRadius : ℝ := S.timeSlack / 16
  let parameterRadius : ℝ := S.parameterRadius / 16
  let fiberRadius : ℝ := min S.stateRadius 1 / 16
  have htimePos : 0 < timeRadius := by
    dsimp [timeRadius]
    exact div_pos S.timeSlack_positive (by norm_num)
  have htimeSmall : 8 * timeRadius < S.timeSlack := by
    dsimp [timeRadius]
    nlinarith [S.timeSlack_positive]
  have hparameterPos : 0 < parameterRadius := by
    dsimp [parameterRadius]
    exact div_pos S.parameterRadius_positive (by norm_num)
  have hparameterSmall : 8 * parameterRadius < S.parameterRadius := by
    dsimp [parameterRadius]
    nlinarith [S.parameterRadius_positive]
  have hfiberPos : 0 < fiberRadius := by
    dsimp [fiberRadius]
    exact div_pos (lt_min S.stateRadius_positive zero_lt_one) (by norm_num)
  have hfiberSmall : 8 * fiberRadius < S.stateRadius := by
    dsimp [fiberRadius]
    have hmin : min S.stateRadius 1 ≤ S.stateRadius := min_le_left _ _
    nlinarith [hmin, S.stateRadius_positive]
  have hfiberLe : fiberRadius ≤ 1 := by
    dsimp [fiberRadius]
    have hmin : min S.stateRadius 1 ≤ 1 := min_le_right _ _
    nlinarith
  refine ⟨{
    timeRadius := timeRadius
    time_positive := htimePos
    time_inside := htimeSmall
    parameterRadius := parameterRadius
    parameter_positive := hparameterPos
    parameter_inside := hparameterSmall
    fiberRadius := fiberRadius
    fiber_positive := hfiberPos
    fiber_inside := hfiberSmall
    transform := zeroStableTransform
    slope := zeroStableSlope
    equations := ?_
    analytic := ?_
    slope_analytic := ?_
    unique := ?_
    constant := 1
    constant_positive := by norm_num
    majorant := zeroStableMajorant
    majorant_nonnegative := ?_
    majorizes := ?_
    summable := ?_
    gevrey := ?_
    slope_gevrey := ?_
  }⟩
  · refine {
      at_zero := ?_
      linear := ?_
      slope := ?_
      conjugacy := ?_
    }
    · intro m x hx
      simp [zeroStableTransform]
    · intro j x hx
      simp [zeroStableTransform]
    · intro j x hx
      simp only [zeroStableSlope]
      exact (stableComposition_eq_zero hfield zeroStableTransform 1 j 0 x).symm
    · intro j m x hx
      have hcomp : stableComposition S zeroStableTransform 0 (j - 1) m x = 0 :=
        stableComposition_eq_zero hfield zeroStableTransform 0 (j - 1) m x
      rw [hcomp]
      by_cases hj : j = 0 <;> by_cases hm : m = 1 <;>
        simp [zeroStableTransform, zeroStableSlope, hj, hm]
  · intro j m
    change AnalyticOnNhd ℂ
      (fun _ : StableSlowPoint S => if j = 0 ∧ m = 1 then (1 : ℂ) else 0)
      (stableSlowBox S (4 * timeRadius) (4 * parameterRadius))
    by_cases h : j = 0 ∧ m = 1
    · rcases h with ⟨rfl, rfl⟩
      simpa using
        (analyticOnNhd_const : AnalyticOnNhd ℂ
          (fun _ : StableSlowPoint S => (1 : ℂ))
          (stableSlowBox S (4 * timeRadius) (4 * parameterRadius)))
    · simpa [h] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ
          (fun _ : StableSlowPoint S => (0 : ℂ))
          (stableSlowBox S (4 * timeRadius) (4 * parameterRadius)))
  · intro j
    exact analyticOnNhd_const
  · intro T b hE j m x hx
    exact zeroStableEquations_unique hfield (4 * timeRadius) (4 * parameterRadius)
      T b hE j m x hx
  · intro j m
    by_cases hm : m = 1 <;> simp [zeroStableMajorant, hm]
  · intro j m x hx
    by_cases hj : j = 0 <;> by_cases hm : m = 1 <;>
      simp [zeroStableTransform, zeroStableMajorant, hj, hm]
  · intro j
    apply summable_of_ne_finset_zero (s := {1})
    intro m hm
    have hm1 : m ≠ 1 := by simpa using hm
    simp [zeroStableMajorant, hm1]
  · intro j
    calc
      (∑' m, zeroStableMajorant j m * fiberRadius ^ m) = fiberRadius := by
        rw [tsum_eq_single 1]
        · simp [zeroStableMajorant]
        · intro m hm
          simp [zeroStableMajorant, hm]
      _ ≤ 1 := hfiberLe
      _ ≤ (1 : ℝ) ^ (j + 1) * (j.factorial : ℝ) := by
        have hfact : 1 ≤ j.factorial :=
          Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j)
        have hfactR : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast hfact
        simpa using hfactR
  · intro j x hx
    simp [zeroStableSlope]

example : ZeroStableNormalizationStatement := zero_stable_normalization_proof

#print axioms zero_stable_normalization_proof

end Hilbert16.Blueprint.Elimination
