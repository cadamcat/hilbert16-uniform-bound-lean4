import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.ScalarSubdivision.CoefficientRationalCorrection
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.ProfileNormalization
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RealProfileNormalization
import Hilbert16.ScalarSubdivision.ScalarFactorRooms
import Hilbert16.ScalarSubdivision.SplitAnalyticField
import Hilbert16.ScalarSubdivision.SplitCoefficientRationalFields
import Hilbert16.ScalarSubdivision.StateIndependentFactor
/-! # Finite normalized analytic rooms for coefficient corrections -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (argumentCube)

/-- A single finite normalized factor family covers the whole ordinary
unit cube. The profile tolerance is fixed before physical outer cuts,
and the weighted profile derivative is uniformly small on these rooms.
Source: 09-subdivision.tex:69–76,238–269,467–477. -/
theorem exists_coefficientScalarFactors {a s n N q : ℕ} {U : Fin s → Space n → ℝ}
    (E : RealComplexStrongUnits U) (C : CoefficientRationalData s N q) (r : Fin n → ℚ)
    (ordinary : Space a → Space n) (weights : Fin (n + (N + q)) → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (baseline : Space a → ℝ) (δ : ℝ), 0 < δ ∧ δ ≤ ε ∧
      ∃ count : ℕ, ∃ factors : Fin count → ScalarFactor a (n + (N + q)),
        (∀ k, ∃ G : BoundedAnalyticField (n + (n + (N + q))),
          ∃ center, ∃ radius : ℝ, ∃ hradius : 0 < radius,
          ∃ hroom : Metric.ball center (2 * radius) ⊆ G.domain,
            factors k = stateIndependentFactor G ordinary center radius hradius hroom) ∧
        (∀ p, ordinary p ∈ argumentCube n → baseline p ≠ 0) ∧
        (∀ k p, (factors k).value p 0 0 = 1) ∧
        (∀ k p X z, (factors k).value p X z = (factors k).value p X 0) ∧
        (∀ k p X, ordinary p ∈ argumentCube n →
          (coefficientRationalFunction E C (splitArgumentMap r
            (complexify (Fin.append (ordinary p) X)))).re =
              baseline p * (factors k).value p X 0) ∧
        ∀ p, ordinary p ∈ argumentCube n → ∀ X : Space (n + (N + q)), ‖X‖ < δ →
          (∀ j, |X j| < ε) ∧
            (∃ k, complexify ((factors k).arguments p X 0) ∈
              Metric.ball (factors k).center (factors k).radius) ∧
            ∀ k, |(factors k).value p X 0 - 1| +
              |∑ j, weights j * X j *
                fderiv ℝ (fun Y => (factors k).value p Y 0) X (Pi.single j 1)| < ε := by
  obtain ⟨F, G, hF, hG, _, hbase⟩ := exists_splitCoefficientRationalFields E C r
  obtain ⟨δ, hδ, hδε, count, factors, hfactor, hv, hn, hsmall⟩ :=
    exists_profileScalarFactors_explicit G ordinary weights (argumentCube_isCompact n)
      (fun y hy => (hbase y hy).2.2) (normalizedField_zero F G hG) hε
  refine ⟨fun p => fieldProfileValue F (ordinary p) 0, δ, hδ, hδε, count, factors,
    ?_, ?_, hn, ?_, ?_, hsmall⟩
  · intro k
    obtain ⟨center, radius, hradius, hroom, hk⟩ := hfactor k
    exact ⟨G, center, radius, hradius, hroom, hk⟩
  · intro p hp
    exact zeroProfile_realValue_nonzero F _ (hbase _ hp).1 (hbase _ hp).2.1
  · intro k p X z
    exact (hv k p X z).trans (hv k p X 0).symm
  · intro k p X hp
    change _ = fieldProfileValue F (ordinary p) 0 * _
    exact (congrArg Complex.re (congrFun hF (complexify (Fin.append (ordinary p) X)))).symm.trans
      ((normalizedField_factorization_at_baseline F G hG (ordinary p) X
      (hbase _ hp).1 (hbase _ hp).2.1).trans
        (congrArg (fun z => fieldProfileValue F (ordinary p) 0 * z) (hv k p X 0).symm)
      )

#print axioms exists_coefficientScalarFactors

end Hilbert16.ScalarSubdivision
