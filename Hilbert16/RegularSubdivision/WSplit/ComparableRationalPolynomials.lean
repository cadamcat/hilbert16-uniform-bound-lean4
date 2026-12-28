import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.ComparablePoleFreeBins
import Hilbert16.RegularSubdivision.WSplit.ComparableStateCharts
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusCuts
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusRegularity
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.ScaledPoleGeometry
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.RegularSubdivision.WSplit.TranslatedPoleProducts
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComparablePoleFreeBins
import Hilbert16.ScalarSubdivision.ComparableRationalPolynomials
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RationalAnalytic
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.RescaledRational
import Hilbert16.ScalarSubdivision.ScaledPoleGeometry
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.TranslatedPoleProducts
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Exact polynomial data for centered comparable charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {a m : ℕ} {f g : PolyFamily_w (a + 1)}
    {F : RegularPolynomialFactorizations_w g} {j : OpenPoleBand_w F}
    {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

def PreparedPoleBand_w.comparableNumerator (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (v : Space (a + 1)) : Polynomial ℝ :=
  let Q := E.preparation.prepared c
  let oldv := PreparedFamily.originalClockPoint Q (Fin.init v) (v (Fin.last a))
  let N := Polynomial.C (Q.side * v (Fin.last a) / oldv (Fin.last a)) *
    poleBandNumerator_w f F j i oldv
  let D := translatedPolynomial (fiberPolynomial_w g oldv)
    ((regularPoleBandCenters_w F j).center i.1 oldv) (stateSign i.2)
  rescaledNumerator N D (E.radiusScale c r (Fin.init v) (v (Fin.last a)))
    (Q.exponent (poleBandRadiusSlot_w f F j m r) : ℝ)

def PreparedPoleBand_w.comparableDenominator (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (v : Space (a + 1)) : Polynomial ℝ :=
  let oldv := PreparedFamily.originalClockPoint
    (E.preparation.prepared c) (Fin.init v) (v (Fin.last a))
  rescaledDenominator (translatedPolynomial (fiberPolynomial_w g oldv)
    ((regularPoleBandCenters_w F j).center i.1 oldv) (stateSign i.2))
    (E.radiusScale c r (Fin.init v) (v (Fin.last a)))

def PreparedPoleBand_w.centeredComparableNumerator (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (center : ℝ) (v : Space (a + 1)) : Polynomial ℝ :=
  translatedPolynomial (E.comparableNumerator c r v) center 1

def PreparedPoleBand_w.centeredComparableDenominator (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (center : ℝ) (v : Space (a + 1)) : Polynomial ℝ :=
  translatedPolynomial (E.comparableDenominator c r v) center 1

theorem PreparedPoleBand_w.centeredComparableNumerator_degree
    (E : PreparedPoleBand_w f F j i earlier) (c : Fin E.preparation.count)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (center : ℝ) (v : Space (a + 1)) :
    (E.centeredComparableNumerator c r center v).natDegree ≤
      max (max f.totalDegree g.totalDegree) (g.totalDegree + 1) := by
  apply (natDegree_translatedPolynomial_le _ _ _).trans
  apply (natDegree_rescaledNumerator_le _ _ _ _).trans
  apply max_le_max
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (poleBandNumerator_degree_w f F j i _)
  · exact Nat.add_le_add_right
      ((natDegree_translatedPolynomial_le _ _ _).trans (natDegree_fiberPolynomial_le_w g _)) 1

theorem PreparedPoleBand_w.centeredComparableDenominator_degree
    (E : PreparedPoleBand_w f F j i earlier) (c : Fin E.preparation.count)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (center : ℝ) (v : Space (a + 1)) :
    (E.centeredComparableDenominator c r center v).natDegree ≤ g.totalDegree := by
  exact (natDegree_translatedPolynomial_le _ _ _).trans
    ((natDegree_rescaledDenominator_le _ _).trans
      ((natDegree_translatedPolynomial_le _ _ _).trans (natDegree_fiberPolynomial_le_w g _)))

/-- Every root factor remains nonzero after scaling and recentering, on
the original factorization base with the exact inverse clock.
Source: 09-subdivision.tex:278–289. -/
theorem PreparedPoleBand_w.centeredComparableDenominator_ne
    (E : PreparedPoleBand_w f F j i earlier) (c : Fin E.preparation.count)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (center : ℝ) (v : Space (a + 1))
    (hv : PreparedFamily.originalClockPoint
      (E.preparation.prepared c) (Fin.init v) (v (Fin.last a)) ∈ F.base j.val)
    (hs : E.radiusScale c r (Fin.init v) (v (Fin.last a)) ≠ 0)
    (z : ℂ) (hpole : ∀ k, z ≠ E.scaledPole c r k v - (center : ℂ)) :
    (E.centeredComparableDenominator c r center v).eval₂ Complex.ofRealHom z ≠ 0 := by
  let oldv := PreparedFamily.originalClockPoint
    (E.preparation.prepared c) (Fin.init v) (v (Fin.last a))
  let s := E.radiusScale c r (Fin.init v) (v (Fin.last a))
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  change (translatedPolynomial (rescaledDenominator
    (translatedPolynomial (fiberPolynomial_w g oldv)
      ((regularPoleBandCenters_w F j).center i.1 oldv) (stateSign i.2)) s) center 1).eval₂
        Complex.ofRealHom z ≠ 0
  rw [eval₂_translatedPolynomial, Complex.ofReal_one, one_mul,
    eval₂_rescaledDenominator, poleBandDenominator_product_w F j i oldv hv]
  apply mul_ne_zero hsc
  apply mul_ne_zero
  · apply mul_ne_zero
    · exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr (F.nonzero j.val oldv hv)
    · apply pow_ne_zero
      rcases stateSign_sign i.2 with h | h <;> rw [h] <;> norm_num
  · apply Finset.prod_ne_zero_iff.mpr
    intro k _
    have hfactor : (s : ℂ) * ((center : ℂ) + z) - poleBandDisplacement_w F j i k oldv =
        (s : ℂ) * (z - (E.scaledPole c r k v - (center : ℂ))) := by
      change _ = (s : ℂ) * (z - (poleBandDisplacement_w F j i k oldv / (s : ℂ) - (center : ℂ)))
      field_simp
      <;> ring
    rw [hfactor]
    exact mul_ne_zero hsc (sub_ne_zero.mpr (hpole k))

#print axioms PreparedPoleBand_w.centeredComparableNumerator_degree
#print axioms PreparedPoleBand_w.centeredComparableDenominator_degree
#print axioms PreparedPoleBand_w.centeredComparableDenominator_ne

end Hilbert16.ScalarSubdivision
