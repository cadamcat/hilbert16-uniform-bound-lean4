import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.FarLeadingFactors
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedFarEstimates
import Hilbert16.RegularSubdivision.WSplit.PreparedNumerators
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusCuts
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusRegularity
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.RegularSubdivision.WSplit.TranslatedPoleProducts
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FarLeadingFactors
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedNumerator
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleExtraction
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.RationalPoleFactors
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.TranslatedPoleProducts
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Exact normalized rational fields from numerator and pole factors -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

theorem rational_leading_pole_factorization_w {N q : ℕ}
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
  rw [Complex.ofReal_div, polynomial_eval_leading_factorization_w numerator hdegree r hu hr]
  push_cast
  rw [hden, div_eq_mul_inv, mul_inv, mul_inv, poleReciprocalUnit_eq_inv,
    zpow_sub₀ huC, zpow_natCast, zpow_natCast]
  ring

theorem poleBand_rational_leading_factorization_w {a : ℕ}
    {g : PolyFamily_w (a + 1)}
    (f : PolyFamily_w (a + 1)) (F : RegularPolynomialFactorizations_w g)
    (j : OpenPoleBand_w F) (i : Fin (poleBandCenterCount_w F j) × Bool)
    (v : Space (a + 1)) (hv : v ∈ F.base j.val)
    (r : Fin (max f.totalDegree g.totalDegree + 1)) (large : Fin (F.degree j.val) → Bool)
    {u : ℝ} (hu : u ≠ 0) (hr : poleBandCoefficients_w f F j i r v ≠ 0)
    (hp : ∀ k, large k = false → poleBandDisplacement_w F j i k v ≠ 0) :
    let poles := fun k => poleBandDisplacement_w F j i k v
    let B := ((fiberPolynomial_w g v).leadingCoeff : ℂ) *
      (stateSign i.2 : ℂ) ^ F.degree j.val * poleAmplitude poles large
    (((poleBandNumerator_w f F j i v).eval u /
      (translatedPolynomial (fiberPolynomial_w g v)
        ((regularPoleBandCenters_w F j).center i.1 v) (stateSign i.2)).eval u : ℝ) : ℂ) =
      (poleBandCoefficients_w f F j i r v : ℂ) * B⁻¹ *
        (u : ℂ) ^ ((r.val : ℤ) - poleStatePower large) *
        (1 + (numeratorCorrection (fun l => poleBandCoefficients_w f F j i l v) r u : ℂ)) *
          poleReciprocalUnit poles large (u : ℂ) := by
  apply rational_leading_pole_factorization_w _ _ (poleBandNumerator_degree_w f F j i v)
    r _ large _ hu hr
  have h := poleBandDenominator_extracted_w F j i v hv large
    (show (u : ℂ) ≠ 0 by exact_mod_cast hu) hp
  exact (Polynomial.eval₂_at_apply Complex.ofRealHom u).symm.trans h

#print axioms rational_leading_pole_factorization_w
#print axioms poleBand_rational_leading_factorization_w

end Hilbert16.ScalarSubdivision
