import Hilbert16.RegularSubdivision.WSplit.PreparedRationalCorrection
import Hilbert16.ScalarSubdivision.AllSmallScalarFactors
import Hilbert16.RegularSubdivision.WSplit.PreparedAllSmallProfiles
/-! # Exact normalized factors on actual prepared profile tuples -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {a m : ℕ} {f g : PolyFamily_w (a + 1)}
    {F : RegularPolynomialFactorizations_w g} {j : OpenPoleBand_w F}
    {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem PreparedPoleBand_w.allSmallField_value (E : PreparedPoleBand_w f F j i earlier)
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool)
    (V : RealComplexStrongUnits (E.preparation.prepared c).unit)
    (R T : Finset (Fin (F.degree j.val))) (denominator oldClock : Fin (poleBandDataCount_w f F j m))
    (B : BoundedAnalyticField
      (((E.preparation.prepared c).argumentCount + (F.degree j.val + F.degree j.val)) +
        (E.allSmallProfiles c r large).count))
    (hB : B.value = fun z => rationalPrefactorFunction V
      (poleBandCorrectionData_w f F j m r large R T) denominator oldClock
        (splitArgumentMap (E.contactPower c) z)) (p : Space a) (τ u : ℝ) :
    fieldProfileValue B (E.allSmallOrdinary c p) ((E.allSmallProfiles c r large).value p τ u) =
      (rationalPrefactorFunction V (poleBandCorrectionData_w f F j m r large R T)
        denominator oldClock (complexify (E.correctionInput c r large p τ u))).re := by
  change (B.value (complexify (Fin.append (E.allSmallOrdinary c p)
    ((E.allSmallProfiles c r large).value p τ u)))).re = _
  simp only [hB]
  apply congrArg (fun z => (rationalPrefactorFunction V
    (poleBandCorrectionData_w f F j m r large R T) denominator oldClock z).re)
  exact (splitArgumentMap_complexify (E.contactPower c)
    (Fin.append (E.allSmallOrdinary c p) ((E.allSmallProfiles c r large).value p τ u))).trans
      (congrArg complexify (E.allSmallInput_identity c r large p τ u))

end Hilbert16.ScalarSubdivision
