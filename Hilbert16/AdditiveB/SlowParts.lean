import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Entry
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Per-entry lateral estimates of the residual slow coefficients

The formal residual coefficients carry their lateral estimates for whole
fixed-side tails, with summable weighted majorants. A single entry (one
transformation or drift coefficient with one state derivative) is one term
of such a tail; its estimates are the single-entry form used by the radial
restriction and the canonical infinite-anchor jets.
Source: `06-additive.tex:296–316,666–726`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Weighted jet bound, Gevrey remainder of the optimal slow truncation, and exponential
comparison of neighbouring anchors, for one residual entry and jets of length at most `D`.
Source: `06-additive.tex:296–316`. -/
def ResidualEntryEstimates {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    (F : AdditiveBFormalCoefficients T) (e : AdditiveBSlowEntry S) (D : ℕ) : Prop :=
  (∃ K : ℝ, 0 < K ∧ ∀ upper q R qArg w z word, T.geometry.threshold < q → 4 * q < R →
      word.length ≤ D →
      additiveBSlowWorkingPoint T F.profileRadius F.ordinaryRadius upper q R qArg w z →
      ‖complexProfileJet word (fun a => T.entry e upper q R (additiveBSlowPoint S qArg w a)) z‖ ≤
        K * Real.rpow ‖w‖ (radialJetWeight S.slow word : ℝ)) ∧
    (∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ upper q R qArg w z word (J : ℕ),
      T.geometry.threshold < q → 4 * q < R → word.length ≤ D → 1 ≤ J → (J : ℝ) ≤ c * ‖w‖ →
      additiveBSlowWorkingPoint T F.profileRadius F.ordinaryRadius upper q R qArg w z →
      ‖complexProfileJet word (fun a => T.entry e upper q R (additiveBSlowPoint S qArg w a) -
          additiveBSlowPartial T F.coefficient e J upper q R (additiveBSlowPoint S qArg w a)) z‖ ≤
        K ^ (J + 1) * (J.factorial : ℝ) *
          Real.rpow ‖w‖ ((radialJetWeight S.slow word : ℝ) - (J : ℝ))) ∧
    (∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ upper q R R' w z word,
      T.geometry.threshold < q → 4 * q < R → R ≤ R' → R' ≤ 2 * R → w ∈ Icc q R →
      word.length ≤ D →
      z ∈ radialProfileBox S.slow (additiveBSlowCenter S) F.profileRadius F.ordinaryRadius R' →
      ‖complexProfileJet word (fun a =>
        T.entry e upper q R (additiveBSlowPoint S q w a) -
        T.entry e upper q R' (additiveBSlowPoint S q w a)) z‖ ≤ K * Real.exp (-c * R))

end Hilbert16.AdditiveB
