import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.FarLeadingFactors
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedNumerator
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleExtraction
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.TranslatedPoleProducts
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Exact normalized rational fields from numerator and pole factors -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

theorem rational_leading_pole_factorization {N q : ℕ}
    (numerator denominator : Polynomial ℝ) (hdegree : numerator.natDegree ≤ N)
    (r : Fin (N + 1)) (poles : Fin q → ℂ) (large : Fin q → Bool) (B : ℂ)
    {u : ℝ} (hu : u ≠ 0) (hr : numerator.coeff r.val ≠ 0)
    (hden : ((denominator.eval u : ℝ) : ℂ) = B * (u : ℂ) ^ poleStatePower large *
      poleCorrectionProduct poles large (u : ℂ)) :
    ((numerator.eval u / denominator.eval u : ℝ) : ℂ) =
      (numerator.coeff r.val : ℂ) * B⁻¹ * (u : ℂ) ^ ((r.val : ℤ) - poleStatePower large) *
        (1 + (numeratorCorrection (fun l : Fin (N + 1) => numerator.coeff l.val) r u : ℂ)) *
          poleReciprocalUnit poles large (u : ℂ) := by
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  rw [Complex.ofReal_div, polynomial_eval_leading_factorization numerator hdegree r hu hr]
  push_cast
  rw [hden, div_eq_mul_inv, mul_inv, mul_inv, poleReciprocalUnit_eq_inv,
    zpow_sub₀ huC, zpow_natCast, zpow_natCast]
  ring

theorem poleBand_rational_leading_factorization {a : ℕ}
    {g : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    (f : MvPolynomial (Fin (a + 1 + 1)) ℝ) (F : RegularPolynomialFactorizations g)
    (j : OpenPoleBand F) (i : Fin (poleBandCenterCount F j) × Bool)
    (v : Space (a + 1)) (hv : v ∈ F.base j.val)
    (r : Fin (max f.totalDegree g.totalDegree + 1)) (large : Fin (F.degree j.val) → Bool)
    {u : ℝ} (hu : u ≠ 0) (hr : poleBandCoefficients f F j i r v ≠ 0)
    (hp : ∀ k, large k = false → poleBandDisplacement F j i k v ≠ 0) :
    let poles := fun k => poleBandDisplacement F j i k v
    let B := ((fiberPolynomial g v).leadingCoeff : ℂ) *
      (stateSign i.2 : ℂ) ^ F.degree j.val * poleAmplitude poles large
    (((poleBandNumerator f F j i v).eval u /
      (translatedPolynomial (fiberPolynomial g v)
        ((regularPoleBandCenters F j).center i.1 v) (stateSign i.2)).eval u : ℝ) : ℂ) =
      (poleBandCoefficients f F j i r v : ℂ) * B⁻¹ *
        (u : ℂ) ^ ((r.val : ℤ) - poleStatePower large) *
        (1 + (numeratorCorrection (fun l => poleBandCoefficients f F j i l v) r u : ℂ)) *
          poleReciprocalUnit poles large (u : ℂ) := by
  apply rational_leading_pole_factorization _ _ (poleBandNumerator_degree f F j i v)
    r _ large _ hu hr
  have h := poleBandDenominator_extracted F j i v hv large
    (show (u : ℂ) ≠ 0 by exact_mod_cast hu) hp
  exact (Polynomial.eval₂_at_apply Complex.ofRealHom u).symm.trans h

#print axioms rational_leading_pole_factorization
#print axioms poleBand_rational_leading_factorization

end Hilbert16.ScalarSubdivision
