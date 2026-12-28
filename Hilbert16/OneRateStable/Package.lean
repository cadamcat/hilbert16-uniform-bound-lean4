import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalArray
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalEquations
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData2
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableSlowBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableSlowPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateStable.Analytic
import Hilbert16.OneRateStable.Arrays
import Hilbert16.OneRateStable.FiberSum
import Hilbert16.OneRateStable.Majorant
import Hilbert16.OneRateStable.Recursion
import Hilbert16.OneRateStable.Scalar
/-!
# The stable one-rate normalization

The unique stable slow graph and tangent-to-identity fiber change, with one
summable fiber-disk majorant for all fiber degrees at each slow order and
Gevrey-1 bounds, on the slow box of a sixteenth of the time slack and of the
parameter radius. The fiber radius is the fixed fraction `1/32` of the state
radius.
Source: `07-regular.tex:205–219,305–332`.
-/

noncomputable section

namespace Hilbert16.OneRateStable

open Set Finset
open scoped ENNReal
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The fiber radius, a fixed fraction of the state radius. -/
def stableFiberRadius (S : StableSpec) : ℝ := S.stateRadius / 32

/-- The Gevrey ratio of the stable coefficients. -/
def stableGevreyRatio (S : StableSpec) : ℝ :=
  6 + 44 * S.timeSlack * S.field.bound / (S.stateRadius / 2)

theorem stableFiberRadius_eq (S : StableSpec) :
    stableFiberRadius S = S.stateRadius / 2 / 16 := by
  unfold stableFiberRadius
  ring

/-- Fiber-summed Gevrey bounds for the weighted majorants. -/
theorem stable_fiberSum_gevrey (S : StableSpec) :
    (∀ j, fiberSum S (ENNReal.ofReal (stableFiberRadius S)) j ≤
      ENNReal.ofReal (gevreySeq (stableFiberRadius S) (stableGevreyRatio S) j)) ∧
    ∀ r, slopeMajorant S r ≤ 2 * ENNReal.ofReal (S.field.bound / (S.stateRadius / 2) *
      (stableGevreyRatio S ^ r * r.factorial)) := by
  have hR : 0 < S.stateRadius / 2 := by linarith [S.stateRadius_positive]
  rw [stableFiberRadius_eq]
  exact gevrey_of_recursion S.timeSlack_positive S.field.bound_positive hR
    (fiberSum_zero_le S _) (slopeMajorant_le_fiberSum S _) (fiberSum_succ_le S _)

theorem coeffMajorant_ne_top (S : StableSpec) (j m : ℕ) : coeffMajorant S j m ≠ ⊤ := by
  have hρ : 0 < stableFiberRadius S := by
    unfold stableFiberRadius
    linarith [S.stateRadius_positive]
  set t := ENNReal.ofReal (stableFiberRadius S)
  have hfin : fiberSum S t j ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((stable_fiberSum_gevrey S).1 j)
  intro htop
  have hle : coeffMajorant S j m * t ^ m ≤ fiberSum S t j :=
    ENNReal.le_tsum (f := fun m => coeffMajorant S j m * t ^ m) m
  have htm : t ^ m ≠ 0 := pow_ne_zero _ (by simpa [t] using hρ)
  rw [htop, ENNReal.top_mul htm] at hle
  exact hfin (top_le_iff.mp hle)

/-- The stable box sits inside the field room, where the Nagumo room is at least
half the time slack. -/
theorem stableBox_subset (S : StableSpec) :
    stableSlowBox S (4 * (S.timeSlack / 16)) (4 * (S.parameterRadius / 16)) ⊆ fieldRoom S := by
  intro x hx
  obtain ⟨⟨t, ht, hst⟩, hη⟩ := hx
  refine ⟨⟨t, ht, ?_⟩, ?_⟩
  · linarith [S.timeSlack_positive]
  · linarith [S.parameterRadius_positive]

theorem slowRoom_ge_half (S : StableSpec) {x : StableSlowPoint S}
    (hx : x ∈ stableSlowBox S (4 * (S.timeSlack / 16)) (4 * (S.parameterRadius / 16))) :
    S.timeSlack / 2 ≤ slowRoom S x := by
  have h4 : 4 * (S.timeSlack / 16) = S.timeSlack / 4 := by ring
  rw [h4] at hx
  have := slowRoom_ge S hx
  linarith [S.timeSlack_positive]

/-- An unweighted bound from a weighted one on the stable box. -/
theorem norm_le_of_weighted {S : StableSpec} {x : StableSlowPoint S}
    (hx : x ∈ stableSlowBox S (4 * (S.timeSlack / 16)) (4 * (S.parameterRadius / 16)))
    {z : ℂ} {j : ℕ} {A : ℝ} (h : ‖z‖ * slowRoom S x ^ j ≤ A) :
    ‖z‖ ≤ A * (2 / S.timeSlack) ^ j := by
  have hD := S.timeSlack_positive
  have hw := slowRoom_ge_half S hx
  have hwpos : 0 < slowRoom S x := by linarith
  have hinv : 1 / slowRoom S x ≤ 2 / S.timeSlack := by
    rw [div_le_div_iff₀ hwpos hD]
    linarith
  have hA : 0 ≤ A := le_trans (by positivity) h
  calc ‖z‖ = ‖z‖ * slowRoom S x ^ j * (1 / slowRoom S x) ^ j := by
        rw [one_div_pow, mul_assoc, mul_one_div_cancel (pow_pos hwpos j).ne', mul_one]
    _ ≤ A * (1 / slowRoom S x) ^ j := by gcongr
    _ ≤ A * (2 / S.timeSlack) ^ j := by gcongr

/-- The Gevrey constant of the stable normalization. -/
def stableConstant (S : StableSpec) : ℝ :=
  stableFiberRadius S + 2 * stableGevreyRatio S / S.timeSlack +
    2 * (S.field.bound / (S.stateRadius / 2))

theorem stableConstant_ge (S : StableSpec) :
    stableFiberRadius S ≤ stableConstant S ∧
      2 * stableGevreyRatio S / S.timeSlack ≤ stableConstant S ∧
        2 * (S.field.bound / (S.stateRadius / 2)) ≤ stableConstant S := by
  have h1 : 0 < stableFiberRadius S := by
    unfold stableFiberRadius; linarith [S.stateRadius_positive]
  have hL : 0 < stableGevreyRatio S := by
    unfold stableGevreyRatio
    have := S.timeSlack_positive
    have := S.field.bound_positive
    have : 0 < S.stateRadius / 2 := by linarith [S.stateRadius_positive]
    positivity
  have h2 : 0 < 2 * stableGevreyRatio S / S.timeSlack := by
    have := S.timeSlack_positive; positivity
  have h3 : 0 < 2 * (S.field.bound / (S.stateRadius / 2)) := by
    have := S.field.bound_positive
    have : 0 < S.stateRadius / 2 := by linarith [S.stateRadius_positive]
    positivity
  unfold stableConstant
  refine ⟨by linarith, by linarith, by linarith⟩

theorem gevrey_le_constant (S : StableSpec) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ stableConstant S)
    (j : ℕ) : (2 / S.timeSlack) ^ j * (c * stableGevreyRatio S ^ j * j.factorial) ≤
      stableConstant S ^ (j + 1) * (j.factorial : ℝ) := by
  have hD := S.timeSlack_positive
  have hL : 0 ≤ stableGevreyRatio S := by
    unfold stableGevreyRatio
    have := S.field.bound_positive
    have : 0 < S.stateRadius / 2 := by linarith [S.stateRadius_positive]
    positivity
  have hratio : 2 * stableGevreyRatio S / S.timeSlack ≤ stableConstant S :=
    (stableConstant_ge S).2.1
  have hC0 : 0 ≤ stableConstant S := le_trans hc0 hc
  have hpow : (2 / S.timeSlack) ^ j * stableGevreyRatio S ^ j ≤ stableConstant S ^ j := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by rw [div_mul_eq_mul_div]; exact hratio) j
  calc (2 / S.timeSlack) ^ j * (c * stableGevreyRatio S ^ j * j.factorial)
      = c * ((2 / S.timeSlack) ^ j * stableGevreyRatio S ^ j) * j.factorial := by ring
    _ ≤ stableConstant S * stableConstant S ^ j * j.factorial := by gcongr
    _ = _ := by rw [pow_succ]; ring

/-- The stable normalization with fiber radius a thirty-second of the state radius. -/
theorem exists_stableNormalization (S : StableSpec) :
    ∃ N : StableFormalNormalization S, N.fiberRadius = S.stateRadius / 32 := by
  have hD := S.timeSlack_positive
  have hP := S.parameterRadius_positive
  have hR := S.stateRadius_positive
  have hρ : 0 < stableFiberRadius S := by unfold stableFiberRadius; linarith
  have hgev := stable_fiberSum_gevrey S
  set t := ENNReal.ofReal (stableFiberRadius S) with ht
  set box := stableSlowBox S (4 * (S.timeSlack / 16)) (4 * (S.parameterRadius / 16)) with hbox
  have hsub : box ⊆ fieldRoom S := stableBox_subset S
  -- fiber sums
  have hterm : ∀ j m, (coeffMajorant S j m * t ^ m).toReal =
      (coeffMajorant S j m).toReal * stableFiberRadius S ^ m := by
    intro j m
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ.le]
  have hfin : ∀ j, fiberSum S t j ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hgev.1 j)
  have hsum : ∀ j, Summable fun m => (coeffMajorant S j m).toReal * stableFiberRadius S ^ m := by
    intro j
    have := ENNReal.summable_toReal (hfin j)
    simpa only [hterm] using this
  have htsum : ∀ j, ∑' m, (coeffMajorant S j m).toReal * stableFiberRadius S ^ m =
      (fiberSum S t j).toReal := by
    intro j
    unfold fiberSum fiberEval
    rw [ENNReal.tsum_toReal_eq (fun m => ENNReal.mul_ne_top (coeffMajorant_ne_top S j m)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
    exact tsum_congr fun m => (hterm j m).symm
  have hgevReal : ∀ j, (fiberSum S t j).toReal ≤
      gevreySeq (stableFiberRadius S) (stableGevreyRatio S) j := fun j =>
    ENNReal.toReal_le_of_le_ofReal (gevreySeq_nonneg hρ.le (by
      unfold stableGevreyRatio
      have := S.field.bound_positive
      have : 0 < S.stateRadius / 2 := by linarith
      positivity) j) (hgev.1 j)
  have hslopeReal : ∀ r, (slopeMajorant S r).toReal ≤
      2 * (S.field.bound / (S.stateRadius / 2)) * (stableGevreyRatio S ^ r * r.factorial) := by
    intro r
    have hnn : 0 ≤ S.field.bound / (S.stateRadius / 2) * (stableGevreyRatio S ^ r *
        r.factorial) := by
      have := S.field.bound_positive
      have : 0 < S.stateRadius / 2 := by linarith
      have : 0 ≤ stableGevreyRatio S := by
        unfold stableGevreyRatio
        have := S.field.bound_positive
        positivity
      positivity
    have h := hgev.2 r
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)] at h
    have := ENNReal.toReal_le_of_le_ofReal (by positivity) h
    linarith
  refine ⟨{
    timeRadius := S.timeSlack / 16
    time_positive := by positivity
    time_inside := by linarith
    parameterRadius := S.parameterRadius / 16
    parameter_positive := by positivity
    parameter_inside := by linarith
    fiberRadius := stableFiberRadius S
    fiber_positive := hρ
    fiber_inside := by unfold stableFiberRadius; linarith
    transform := stableTransform S
    slope := stableSlope S
    equations := stableTransform_equations S _
    analytic := fun j m => (analyticOnNhd_stableTransform S j m).mono hsub
    slope_analytic := fun j => (analyticOnNhd_stableSlope S j).mono hsub
    unique := fun T b hE => stableTransform_unique S T b hE
    constant := stableConstant S
    constant_positive := lt_of_lt_of_le hρ (stableConstant_ge S).1
    majorant := fun j m => (coeffMajorant S j m).toReal * (2 / S.timeSlack) ^ j
    majorant_nonnegative := fun j m => by positivity
    majorizes := ?_
    summable := ?_
    gevrey := ?_
    slope_gevrey := ?_ }, rfl⟩
  · intro j m x hx
    refine norm_le_of_weighted hx ?_
    exact (ENNReal.ofReal_le_iff_le_toReal (coeffMajorant_ne_top S j m)).mp
      (le_coeffMajorant S (hsub hx) j m)
  · intro j
    have := (hsum j).mul_left ((2 / S.timeSlack) ^ j)
    refine this.congr fun m => ?_
    ring
  · intro j
    have hEq : ∑' m, (coeffMajorant S j m).toReal * (2 / S.timeSlack) ^ j *
        stableFiberRadius S ^ m = (2 / S.timeSlack) ^ j * (fiberSum S t j).toReal := by
      rw [← htsum j, ← tsum_mul_left]
      exact tsum_congr fun m => by ring
    rw [hEq]
    calc (2 / S.timeSlack) ^ j * (fiberSum S t j).toReal
        ≤ (2 / S.timeSlack) ^ j * gevreySeq (stableFiberRadius S) (stableGevreyRatio S) j := by
          gcongr
          exact hgevReal j
      _ ≤ _ := gevrey_le_constant S hρ.le (stableConstant_ge S).1 j
  · intro j x hx
    have hw : ‖stableSlope S j x‖ * slowRoom S x ^ j ≤ (slopeMajorant S j).toReal := by
      have hne : slopeMajorant S j ≠ ⊤ := ne_top_of_le_ne_top (by
        exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) (hgev.2 j)
      exact (ENNReal.ofReal_le_iff_le_toReal hne).mp (le_slopeMajorant S (hsub hx) j)
    have h1 := norm_le_of_weighted hx (hw.trans (hslopeReal j))
    have hc0 : 0 ≤ 2 * (S.field.bound / (S.stateRadius / 2)) := by
      have := S.field.bound_positive
      have : 0 < S.stateRadius / 2 := by linarith
      positivity
    calc ‖stableSlope S j x‖ ≤ 2 * (S.field.bound / (S.stateRadius / 2)) *
          (stableGevreyRatio S ^ j * j.factorial) * (2 / S.timeSlack) ^ j := h1
      _ = (2 / S.timeSlack) ^ j * (2 * (S.field.bound / (S.stateRadius / 2)) *
          stableGevreyRatio S ^ j * j.factorial) := by ring
      _ ≤ _ := gevrey_le_constant S hc0 (stableConstant_ge S).2.2 j

end Hilbert16.OneRateStable

namespace Hilbert16.Blueprint.Packages

open Hilbert16.Blueprint.Elimination

/-- The unique stable slow graph and tangent-to-identity fiber change, with one
summable fiber-disk majorant and Gevrey-1 bounds; the fiber room is the fraction
`1/32` of the state radius.
Source: `07-regular.tex:205–219,305–332`. -/
theorem one_rate_stable_normalization_proof : ∃ κ : StableRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ S : StableSpec, ∃ N : StableFormalNormalization S,
      κ (stableRoomData S) * S.stateRadius ≤ N.fiberRadius := by
  refine ⟨fun _ => 1 / 32, fun _ => by norm_num, fun S => ?_⟩
  obtain ⟨N, hN⟩ := Hilbert16.OneRateStable.exists_stableNormalization S
  exact ⟨N, by rw [hN]; linarith⟩

end Hilbert16.Blueprint.Packages
