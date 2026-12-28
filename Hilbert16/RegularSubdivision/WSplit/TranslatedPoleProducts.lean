import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleExtraction
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.TranslatedPoleProducts
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Exact translated denominator products in signed state coordinates -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {a : ℕ} {g : PolyFamily_w (a + 1)}

theorem poleBandDenominator_product_w (F : RegularPolynomialFactorizations_w g)
    (j : OpenPoleBand_w F) (i : Fin (poleBandCenterCount_w F j) × Bool)
    (v : Space (a + 1)) (hv : v ∈ F.base j.val) (u : ℂ) :
    (translatedPolynomial (fiberPolynomial_w g v)
      ((regularPoleBandCenters_w F j).center i.1 v) (stateSign i.2)).eval₂ Complex.ofRealHom u =
      ((fiberPolynomial_w g v).leadingCoeff : ℂ) * (stateSign i.2 : ℂ) ^ F.degree j.val *
        ∏ k, (u - poleBandDisplacement_w F j i k v) := by
  rw [translatedPolynomial, Polynomial.eval₂_comp]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X]
  rw [F.eval j.val v hv]
  change ((fiberPolynomial_w g v).leadingCoeff : ℂ) *
    (∏ k, (((regularPoleBandCenters_w F j).center i.1 v : ℂ) + (stateSign i.2 : ℂ) * u -
      F.pole j.val k v)) = _
  have hlin (k : Fin (F.degree j.val)) :
      ((regularPoleBandCenters_w F j).center i.1 v : ℂ) + (stateSign i.2 : ℂ) * u -
        F.pole j.val k v = (stateSign i.2 : ℂ) * (u - poleBandDisplacement_w F j i k v) := by
    unfold poleBandDisplacement_w
    rcases stateSign_sign i.2 with hs | hs <;> rw [hs] <;> push_cast <;> ring
  simp_rw [hlin]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- The complete denominator has an exact base prefactor, an integral
state power and a normalized product, retaining all root multiplicities.
Source: 09-subdivision.tex:223–242. -/
theorem poleBandDenominator_extracted_w (F : RegularPolynomialFactorizations_w g)
    (j : OpenPoleBand_w F) (i : Fin (poleBandCenterCount_w F j) × Bool)
    (v : Space (a + 1)) (hv : v ∈ F.base j.val) (large : Fin (F.degree j.val) → Bool)
    {u : ℂ} (hu : u ≠ 0)
    (hp : ∀ k, large k = false → poleBandDisplacement_w F j i k v ≠ 0) :
    (translatedPolynomial (fiberPolynomial_w g v)
      ((regularPoleBandCenters_w F j).center i.1 v) (stateSign i.2)).eval₂ Complex.ofRealHom u =
      (((fiberPolynomial_w g v).leadingCoeff : ℂ) * (stateSign i.2 : ℂ) ^ F.degree j.val *
        poleAmplitude (fun k => poleBandDisplacement_w F j i k v) large) *
        u ^ poleStatePower large *
          poleCorrectionProduct (fun k => poleBandDisplacement_w F j i k v) large u := by
  rw [poleBandDenominator_product_w F j i v hv,
    poleProduct_factorization _ large hu hp]
  ring

#print axioms poleBandDenominator_product_w
#print axioms poleBandDenominator_extracted_w

end Hilbert16.ScalarSubdivision
