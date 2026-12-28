import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Tactic.GCongr
import Hilbert16.TerminalModels.MultilinearCoordinates
/-! # Analytic realization of bounded coordinate coefficient multipliers -/

noncomputable section

namespace Hilbert16.TerminalModels

open scoped BigOperators NNReal ENNReal

universe u

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] {n : ℕ}

def coordinateSeries (p : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜)
    (w : ∀ m : ℕ, (Fin m → Fin n) → 𝕜) : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜 :=
  fun m => coordinateExpansion (p m) (w m)

/-- Bounded coordinate coefficient multipliers retain positive convergence
radius. The dimension loss is fixed before any differentiated request. -/
theorem coordinateSeries_radius_pos
    (p : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜) (hp : 0 < p.radius)
    (w : ∀ m : ℕ, (Fin m → Fin n) → 𝕜)
    (C : ℝ) (hC : 0 ≤ C) (hw : ∀ m k, ‖w m k‖ ≤ C) :
    0 < (coordinateSeries p w).radius := by
  obtain ⟨B, A, hB, hA, hbound⟩ := p.le_mul_pow_of_radius_pos hp
  let T : ℝ := (n : ℝ) + 1
  have hT : 0 < T := by dsimp [T]; positivity
  have hTA : 0 < T * A := mul_pos hT hA
  let R : ℝ≥0 := ⟨(T * A)⁻¹, (inv_pos.mpr hTA).le⟩
  have hR : (0 : ℝ≥0∞) < R := by
    exact_mod_cast inv_pos.mpr hTA
  apply hR.trans_le
  apply (coordinateSeries p w).le_radius_of_bound (C * B)
  intro m
  have hcoeff : ‖coordinateSeries p w m‖ ≤ C * T ^ m * (B * A ^ m) := by
    calc
      ‖coordinateSeries p w m‖ ≤ C * (n : ℝ) ^ m * ‖p m‖ :=
        coordinateExpansion_norm_le (p m) (w m) C hC (hw m)
      _ ≤ C * T ^ m * (B * A ^ m) := by
        gcongr
        · dsimp [T]; linarith
        · exact hbound m
  calc
    ‖coordinateSeries p w m‖ * (R : ℝ) ^ m ≤
        (C * T ^ m * (B * A ^ m)) * (R : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right hcoeff (pow_nonneg R.coe_nonneg m)
    _ = (C * B) * ((T * A) ^ m * ((T * A)⁻¹) ^ m) := by
      change (C * T ^ m * (B * A ^ m)) * ((T * A)⁻¹) ^ m = _
      simp only [mul_pow]
      ring
    _ = C * B := by rw [← mul_pow, mul_inv_cancel₀ hTA.ne', one_pow, mul_one]

variable [CompleteSpace 𝕜]

/-- The transformed coefficients are realized by an actual analytic function
on a nonempty open ball. -/
theorem coordinateSeries_analyticAt_zero
    (p : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) 𝕜) (hp : 0 < p.radius)
    (w : ∀ m : ℕ, (Fin m → Fin n) → 𝕜)
    (C : ℝ) (hC : 0 ≤ C) (hw : ∀ m k, ‖w m k‖ ≤ C) :
    AnalyticAt 𝕜 (coordinateSeries p w).sum 0 :=
  ((coordinateSeries p w).hasFPowerSeriesOnBall
    (coordinateSeries_radius_pos p hp w C hC hw)).hasFPowerSeriesAt.analyticAt

#print axioms coordinateSeries_radius_pos
#print axioms coordinateSeries_analyticAt_zero

end Hilbert16.TerminalModels
