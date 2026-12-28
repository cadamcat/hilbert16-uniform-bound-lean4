import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchExtensions
import Hilbert16.ScalarSubdivision.CriticalBranchOuterFields
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
/-! # Quantitative nonvanishing of actual normalized monomial fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

theorem normalized_monomial_factor_lower_bound {e : ℂ} {ε : ℝ} (he : ‖e‖ ≤ ε) :
    1 - ε ≤ ‖1 + e‖ := by
  have h := norm_sub_le (1 + e) e
  simp only [add_sub_cancel_right, norm_one] at h
  linarith

theorem monomial_field_lower_bound {F b z e : ℂ} {m : ℕ} {ε : ℝ}
    (hfield : F = b * z ^ m * (1 + e)) (he : ‖e‖ ≤ ε) :
    ‖b‖ * ‖z‖ ^ m * (1 - ε) ≤ ‖F‖ := by
  rw [hfield, norm_mul, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (normalized_monomial_factor_lower_bound he)
    (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

/-- The uniform normalized margin bounds the actual physical field
relative to its nonzero leading monomial. Source: 09-subdivision.tex:470–477. -/
theorem monomial_actual_lower_bound (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} {E : ℂ → ℂ} {ε : ℝ}
    (hfield : ∀ z, z ≠ 0 → C.translatedExtension q z =
      (C.coefficient (n + 1) q : ℂ) * z ^ (n + 1) * (1 + E z))
    {x : Space (a + 2)} (hx : x ∈ P.region) (hqx : clockBasePoint P x = q)
    (hr : (C.positiveCenterPiece.coordinate x).2 ≠ 0)
    (hE : ‖E (C.positiveCenterPiece.coordinate x).2‖ ≤ ε) :
    |C.coefficient (n + 1) q| * |(C.positiveCenterPiece.coordinate x).2| ^ (n + 1) *
        (1 - ε) ≤
      |C.positiveCenterPiece.scalar (fun j => x (Fin.castAdd 2 j))
        (C.positiveCenterPiece.coordinate x)| := by
  have hlower := monomial_field_lower_bound (hfield _ (by exact_mod_cast hr)) hE
  have hactual := C.translatedExtension_actual hx
  rw [hqx] at hactual
  rw [hactual] at hlower
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hlower

end RegularCriticalBranch

#print axioms normalized_monomial_factor_lower_bound
#print axioms monomial_field_lower_bound
#print axioms RegularCriticalBranch.monomial_actual_lower_bound

end Hilbert16.ScalarSubdivision
