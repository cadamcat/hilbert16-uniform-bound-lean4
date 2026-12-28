import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.ComplexifiedMultilinear
import Hilbert16.TerminalModels.RealFactorCharts
import Hilbert16.TerminalModels.SeriesMultipliers
/-! # Holomorphic realization of real finite-dimensional analytic series -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Filter
open scoped BigOperators NNReal ENNReal Topology

variable {n : ℕ}

def complexifiedSeries (p : FormalMultilinearSeries ℝ (Space n) ℝ) :
    FormalMultilinearSeries ℂ (ComplexSpace n) ℂ :=
  fun m => complexifiedMultilinear (p m)

/-- The fixed dimension loss in complex extension still leaves one positive
convergence radius for the entire original multilinear series. -/
theorem complexifiedSeries_radius_pos (p : FormalMultilinearSeries ℝ (Space n) ℝ)
    (hp : 0 < p.radius) : 0 < (complexifiedSeries p).radius := by
  obtain ⟨B, A, hB, hA, hbound⟩ := p.le_mul_pow_of_radius_pos hp
  let T : ℝ := (n : ℝ) + 1
  have hT : 0 < T := by dsimp [T]; positivity
  have hTA : 0 < T * A := mul_pos hT hA
  let R : ℝ≥0 := ⟨(T * A)⁻¹, (inv_pos.mpr hTA).le⟩
  have hR : (0 : ℝ≥0∞) < R := by exact_mod_cast inv_pos.mpr hTA
  apply hR.trans_le
  apply (complexifiedSeries p).le_radius_of_bound B
  intro m
  have hcoeff : ‖complexifiedSeries p m‖ ≤ T ^ m * (B * A ^ m) := by
    calc
      ‖complexifiedSeries p m‖ ≤ (n : ℝ) ^ m * ‖p m‖ :=
        complexifiedMultilinear_norm_le (p m)
      _ ≤ T ^ m * (B * A ^ m) := by
        gcongr
        · dsimp [T]; linarith
        · exact hbound m
  calc
    ‖complexifiedSeries p m‖ * (R : ℝ) ^ m ≤
        (T ^ m * (B * A ^ m)) * (R : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right hcoeff (pow_nonneg R.coe_nonneg m)
    _ = B * ((T * A) ^ m * ((T * A)⁻¹) ^ m) := by
      change (T ^ m * (B * A ^ m)) * ((T * A)⁻¹) ^ m = _
      simp only [mul_pow]
      ring
    _ = B := by rw [← mul_pow, mul_inv_cancel₀ hTA.ne', one_pow, mul_one]

theorem complexifiedSeries_analyticAt_zero (p : FormalMultilinearSeries ℝ (Space n) ℝ)
    (hp : 0 < p.radius) : AnalyticAt ℂ (complexifiedSeries p).sum 0 :=
  ((complexifiedSeries p).hasFPowerSeriesOnBall
    (complexifiedSeries_radius_pos p hp)).hasFPowerSeriesAt.analyticAt

/-- The actual holomorphic sum agrees with the supplied real analytic germ,
using equality of the original coefficients and actual convergent sums. -/
theorem complexifiedSeries_realizes {f : Space n → ℝ}
    (p : FormalMultilinearSeries ℝ (Space n) ℝ) (hf : HasFPowerSeriesAt f p 0) :
    AnalyticAt ℂ (complexifiedSeries p).sum 0 ∧
      ∀ᶠ x in 𝓝 (0 : Space n),
        (complexifiedSeries p).sum (complexify x) = (f x : ℂ) := by
  have hp : 0 < p.radius := hf.radius_pos
  have hcp := (complexifiedSeries p).hasFPowerSeriesOnBall
    (complexifiedSeries_radius_pos p hp)
  have ht : Tendsto (complexify (a := n)) (𝓝 0) (𝓝 0) := by
    simpa only [complexifyLinear_apply, map_zero] using!
      (complexifyLinear n).continuous.tendsto (0 : Space n)
  refine ⟨complexifiedSeries_analyticAt_zero p hp, ?_⟩
  filter_upwards [hf.eventually_hasSum, ht.eventually hcp.eventually_hasSum] with x hr hc
  have hr' : HasSum (fun m => (p m (fun _ => x) : ℂ)) (f x : ℂ) := by
    simpa only [zero_add, Complex.ofRealCLM_apply] using! Complex.ofRealCLM.hasSum hr
  have hc' : HasSum (fun m => (p m (fun _ => x) : ℂ))
      ((complexifiedSeries p).sum (complexify x)) := by
    have hcoeff (m : ℕ) : complexifiedSeries p m (fun _ => complexify x) =
        (p m (fun _ => x) : ℂ) := by
      exact complexifiedMultilinear_real (p m) (fun _ => x)
    simpa only [zero_add, hcoeff] using hc
  exact hc'.unique hr'

#print axioms complexifiedSeries_radius_pos
#print axioms complexifiedSeries_realizes

end Hilbert16.TerminalModels
