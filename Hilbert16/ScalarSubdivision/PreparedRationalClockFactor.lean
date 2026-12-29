import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
/-! # Positive amplitude and exact Euler multiplier of prepared rational data -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic argumentCube)

theorem rational_prepared_clock_factor {τ B U t : ℝ} (hτ : 0 < τ) (hB : 0 < B) (hU : 0 < U)
    (e : ℚ) (σ f : ℝ) (ht : t = B * Real.rpow τ (e : ℝ) * U) :
    σ * τ / t * f = B⁻¹ * Real.rpow τ ((1 - e : ℚ) : ℝ) * (σ / U * f) := by
  rw [ht, Rat.cast_sub, Rat.cast_one]
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_sub hτ, Real.rpow_one]
  field_simp [ne_of_gt hB, ne_of_gt hU, ne_of_gt (Real.rpow_pos_of_pos hτ (e : ℝ))]

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

end Hilbert16.ScalarSubdivision
