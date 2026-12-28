import Hilbert16.ScalarSubdivision.NormalizedNumerator
import Hilbert16.ScalarSubdivision.PoleRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedPoleDirections
import Hilbert16.ScalarSubdivision.RationalProfiles
/-! # Real coordinate identities for exact prepared pole corrections -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

theorem poleProfileUnit_mul_re (pole : ℂ) (U X : ℝ) (large : Bool) :
    (poleProfileUnit pole U large * (X : ℂ)).re =
      (poleDirection pole).re * (if large then U else U⁻¹) * X := by
  cases large
  · change (star (poleDirection pole) / (U : ℂ) * (X : ℂ)).re = _
    rw [div_eq_mul_inv, ← Complex.ofReal_inv]
    simp [Complex.mul_re, Complex.mul_im]
  · simp [poleProfileUnit, Complex.mul_re, Complex.mul_im]

theorem poleProfileUnit_mul_im (pole : ℂ) (U X : ℝ) (large : Bool) :
    (poleProfileUnit pole U large * (X : ℂ)).im =
      (poleDirection pole).im * (if large then U else -U⁻¹) * X := by
  cases large
  · change (star (poleDirection pole) / (U : ℂ) * (X : ℂ)).im = _
    rw [div_eq_mul_inv, ← Complex.ofReal_inv]
    simp [Complex.mul_re, Complex.mul_im]
  · simp [poleProfileUnit, Complex.mul_re, Complex.mul_im]

theorem numeratorCorrection_eq_nonleading_sum {N : ℕ} (c : Fin (N + 1) → ℝ)
    (r : Fin (N + 1)) (u : ℝ) :
    numeratorCorrection c r u = ∑ k : Fin (Finset.univ.erase r).card,
      numeratorRatio c r (nonleadingIndex r k) u := by
  have h := (((Finset.univ.erase r).equivFin).symm).sum_comp
    (fun k : (Finset.univ.erase r : Finset (Fin (N + 1))) => numeratorRatio c r k.val u)
  unfold numeratorCorrection
  rw [← Finset.sum_coe_sort]
  exact h.symm

#print axioms poleProfileUnit_mul_re
#print axioms poleProfileUnit_mul_im
#print axioms numeratorCorrection_eq_nonleading_sum

end Hilbert16.ScalarSubdivision
