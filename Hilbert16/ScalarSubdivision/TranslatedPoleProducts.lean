import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ComplexRoots
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleExtraction
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Exact translated denominator products in signed state coordinates -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {a : ℕ} {g : MvPolynomial (Fin (a + 1 + 1)) ℝ}

theorem poleBandDenominator_product (F : RegularPolynomialFactorizations g)
    (j : OpenPoleBand F) (i : Fin (poleBandCenterCount F j) × Bool)
    (v : Space (a + 1)) (hv : v ∈ F.base j.val) (u : ℂ) :
    (translatedPolynomial (fiberPolynomial g v)
      ((regularPoleBandCenters F j).center i.1 v) (stateSign i.2)).eval₂ Complex.ofRealHom u =
      ((fiberPolynomial g v).leadingCoeff : ℂ) * (stateSign i.2 : ℂ) ^ F.degree j.val *
        ∏ k, (u - poleBandDisplacement F j i k v) := by
  rw [translatedPolynomial, Polynomial.eval₂_comp]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X]
  rw [eval₂_fiberPolynomial_complex, F.eval j.val v hv]
  change ((fiberPolynomial g v).leadingCoeff : ℂ) *
    (∏ k, (((regularPoleBandCenters F j).center i.1 v : ℂ) + (stateSign i.2 : ℂ) * u -
      F.pole j.val k v)) = _
  have hlin (k : Fin (F.degree j.val)) :
      ((regularPoleBandCenters F j).center i.1 v : ℂ) + (stateSign i.2 : ℂ) * u -
        F.pole j.val k v = (stateSign i.2 : ℂ) * (u - poleBandDisplacement F j i k v) := by
    unfold poleBandDisplacement
    rcases stateSign_sign i.2 with hs | hs <;> rw [hs] <;> push_cast <;> ring
  simp_rw [hlin]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- The complete denominator has an exact base prefactor, an integral
state power and a normalized product, retaining all root multiplicities.
Source: 09-subdivision.tex:223–242. -/
theorem poleBandDenominator_extracted (F : RegularPolynomialFactorizations g)
    (j : OpenPoleBand F) (i : Fin (poleBandCenterCount F j) × Bool)
    (v : Space (a + 1)) (hv : v ∈ F.base j.val) (large : Fin (F.degree j.val) → Bool)
    {u : ℂ} (hu : u ≠ 0)
    (hp : ∀ k, large k = false → poleBandDisplacement F j i k v ≠ 0) :
    (translatedPolynomial (fiberPolynomial g v)
      ((regularPoleBandCenters F j).center i.1 v) (stateSign i.2)).eval₂ Complex.ofRealHom u =
      (((fiberPolynomial g v).leadingCoeff : ℂ) * (stateSign i.2 : ℂ) ^ F.degree j.val *
        poleAmplitude (fun k => poleBandDisplacement F j i k v) large) *
        u ^ poleStatePower large *
          poleCorrectionProduct (fun k => poleBandDisplacement F j i k v) large u := by
  rw [poleBandDenominator_product F j i v hv,
    poleProduct_factorization _ large hu hp]
  ring

#print axioms poleBandDenominator_product
#print axioms poleBandDenominator_extracted

end Hilbert16.ScalarSubdivision
