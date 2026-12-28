import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AllSmallRationalField
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.ScalarSubdivision.ContactProfiles
import Hilbert16.ScalarSubdivision.DirectionalContactSubdivision
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PreparedAllSmallProfiles
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedRationalCorrection
import Hilbert16.ScalarSubdivision.ProfileNormalization
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RationalPrefactorField
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RealProfileNormalization
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ScalarFactorRooms
import Hilbert16.ScalarSubdivision.SplitAnalyticField
import Hilbert16.ScalarSubdivision.StateIndependentFactor
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Exact normalized factors on actual prepared profile tuples -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {a m : ℕ} {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    {F : RegularPolynomialFactorizations g} {j : OpenPoleBand F}
    {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem PreparedPoleBand.allSmallField_value (E : PreparedPoleBand f F j i earlier)
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool)
    (V : RealComplexStrongUnits (E.preparation.prepared c).unit)
    (R T : Finset (Fin (F.degree j.val))) (denominator oldClock : Fin (poleBandDataCount f F j m))
    (B : BoundedAnalyticField
      (((E.preparation.prepared c).argumentCount + (F.degree j.val + F.degree j.val)) +
        (E.allSmallProfiles c r large).count))
    (hB : B.value = fun z => rationalPrefactorFunction V
      (poleBandCorrectionData f F j m r large R T) denominator oldClock
        (splitArgumentMap (E.contactPower c) z)) (p : Space a) (τ u : ℝ) :
    fieldProfileValue B (E.allSmallOrdinary c p) ((E.allSmallProfiles c r large).value p τ u) =
      (rationalPrefactorFunction V (poleBandCorrectionData f F j m r large R T)
        denominator oldClock (complexify (E.correctionInput c r large p τ u))).re := by
  change (B.value (complexify (Fin.append (E.allSmallOrdinary c p)
    ((E.allSmallProfiles c r large).value p τ u)))).re = _
  simp only [hB]
  apply congrArg (fun z => (rationalPrefactorFunction V
    (poleBandCorrectionData f F j m r large R T) denominator oldClock z).re)
  exact (splitArgumentMap_complexify (E.contactPower c)
    (Fin.append (E.allSmallOrdinary c p) ((E.allSmallProfiles c r large).value p τ u))).trans
      (congrArg complexify (E.allSmallInput_identity c r large p τ u))

/-- One finite family of normalized factors represents the exact rational
prefactor on the actual profile tuple. Its tolerance is chosen before any
physical far cut. Source: 09-subdivision.tex:233–269. -/
theorem PreparedPoleBand.exists_allSmallScalarFactors (E : PreparedPoleBand f F j i earlier)
    (c : Fin E.preparation.count) (r : Fin (max f.totalDegree g.totalDegree + 1))
    (large : Fin (F.degree j.val) → Bool)
    (V : RealComplexStrongUnits (E.preparation.prepared c).unit)
    (R T : Finset (Fin (F.degree j.val))) (denominator oldClock : Fin (poleBandDataCount f F j m))
    (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (baseline : Space a → ℝ) (δ : ℝ), 0 < δ ∧ δ ≤ ε ∧
      ∃ q : ℕ, ∃ factors : Fin q → ScalarFactor a (E.allSmallProfiles c r large).count,
        (∀ k, ∃ G : BoundedAnalyticField
          (((E.preparation.prepared c).argumentCount + (F.degree j.val + F.degree j.val)) +
            (E.allSmallProfiles c r large).count),
          ∃ center, ∃ radius : ℝ, ∃ hradius : 0 < radius,
          ∃ hroom : Metric.ball center (2 * radius) ⊆ G.domain,
            factors k = stateIndependentFactor G (E.allSmallOrdinary c) center radius hradius hroom) ∧
        (∀ p, E.allSmallOrdinary c p ∈ pureArgumentBox
          (E.preparation.prepared c).argumentCount (F.degree j.val) K → baseline p ≠ 0) ∧
        (∀ k p, (factors k).value p 0 0 = 1) ∧
        (∀ k p X z, (factors k).value p X z = (factors k).value p X 0) ∧
        (∀ k p τ u, E.allSmallOrdinary c p ∈ pureArgumentBox
          (E.preparation.prepared c).argumentCount (F.degree j.val) K →
          (rationalPrefactorFunction V (poleBandCorrectionData f F j m r large R T)
            denominator oldClock (complexify (E.correctionInput c r large p τ u))).re =
              baseline p * (factors k).value p ((E.allSmallProfiles c r large).value p τ u) 0) ∧
        ∀ p, E.allSmallOrdinary c p ∈ pureArgumentBox
          (E.preparation.prepared c).argumentCount (F.degree j.val) K →
          ∀ X : Space (E.allSmallProfiles c r large).count, ‖X‖ < δ →
            (∀ l, |X l| < ε) ∧
            (∃ k, complexify ((factors k).arguments p X 0) ∈
              Metric.ball (factors k).center (factors k).radius) ∧
            ∀ k, |(factors k).value p X 0 - 1| +
              |∑ l, ((E.allSmallProfiles c r large).statePower l : ℝ) * X l *
                fderiv ℝ (fun Y => (factors k).value p Y 0) X (Pi.single l 1)| < ε := by
  obtain ⟨B, G, hB, hG, _, hbase⟩ := exists_allSmallRationalFields V
    (poleBandCorrectionData f F j m r large R T) denominator oldClock (E.contactPower c) K
  obtain ⟨δ, hδ, hδε, q, factors, hfactor, hv, hn, hsmall⟩ :=
    exists_profileScalarFactors_explicit G (E.allSmallOrdinary c)
      (fun l => ((E.allSmallProfiles c r large).statePower l : ℝ))
      (pureArgumentBox_isCompact (E.preparation.prepared c).argumentCount (F.degree j.val) K)
      (fun y hy => (hbase y hy).2.2) (normalizedField_zero B G hG) hε
  refine ⟨fun p => fieldProfileValue B (E.allSmallOrdinary c p) 0,
    δ, hδ, hδε, q, factors, ?_, ?_, hn, ?_, ?_, hsmall⟩
  · intro k
    obtain ⟨center, radius, hradius, hroom, hk⟩ := hfactor k
    exact ⟨G, center, radius, hradius, hroom, hk⟩
  · intro p hp
    exact zeroProfile_realValue_nonzero B _ (hbase _ hp).1 (hbase _ hp).2.1
  · intro k p X z
    exact (hv k p X z).trans (hv k p X 0).symm
  · intro k p τ u hp
    exact (E.allSmallField_value c r large V R T denominator oldClock B hB p τ u).symm.trans
      ((normalizedField_factorization_at_baseline B G hG (E.allSmallOrdinary c p)
        ((E.allSmallProfiles c r large).value p τ u) (hbase _ hp).1 (hbase _ hp).2.1).trans
          (congrArg (fun z => fieldProfileValue B (E.allSmallOrdinary c p) 0 * z)
            (hv k p ((E.allSmallProfiles c r large).value p τ u) 0).symm))

#print axioms PreparedPoleBand.allSmallField_value
#print axioms PreparedPoleBand.exists_allSmallScalarFactors

end Hilbert16.ScalarSubdivision
