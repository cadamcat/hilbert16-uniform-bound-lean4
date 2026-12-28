import Hilbert16.AdditiveB.FormalCoefficients
import Hilbert16.AdditiveB.Pending.ResidualInfiniteOfFormal
import Hilbert16.AdditiveB.Pending.ResidualRadialOfFormal
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Entry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteRadialCoefficientJets
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Slow coefficients of the actual residual transformation and drift

The formal slow series is taken on rooms that are one fixed fraction of the
rooms of the transformation; the actual residual entries, with the state
kept as an independent ordinary argument, have weighted Gevrey errors
against it and exponentially close neighbouring anchors. Their radial
restrictions and canonical infinite-anchor jets form the slow coefficient
library. Source: `06-additive.tex:11–15,285–316,410–430,416–726,735–741`.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

open Elimination Hilbert16.AdditiveB

/-- The slow coefficient library of a residual transformation, on formal rooms that are a
fixed fraction of the rooms of the transformation.
Source: `06-additive.tex:11–15,285–316,410–430,416–726,735–741`. -/
theorem additive_b_slow_coefficients_proof :
    ∃ κ : AdditiveBRoomData → ℝ, (∀ D, 0 < κ D) ∧ ∀ {S : AdditiveBSpec}
      (T : AdditiveBResidualTransformation S), ∃ A : AdditiveBSlowCoefficientLibrary T,
        κ (additiveBRoomData S) * T.profileRadius ≤ A.formal.profileRadius ∧
        κ (additiveBRoomData S) * min T.parameterRadius T.stateRadius ≤ A.formal.ordinaryRadius ∧
        κ (additiveBRoomData S) * T.fastRadius ≤ A.formal.fastRadius := by
  obtain ⟨c, hc, hformal⟩ := exists_residual_formal_coefficients
  refine ⟨c, fun D => (hc D).1, fun {S} T => ?_⟩
  obtain ⟨F, hFρ, hFo, hFf⟩ := hformal T
  have hR := fun (length : ℕ) (entries : Fin length → AdditiveBSlowEntry S)
      (degree : Fin length → ℚ) (B : FormalSlowPrimitives (F.series entries degree))
      (D : ℕ) (upper : Bool) => exists_residual_radial_of_formal F length entries degree B D upper
  choose C hCθ hCρ hCo hCc using hR
  refine ⟨{
    formal := F
    radial := C
    threshold_identity := hCθ
    profile_identity := hCρ
    ordinary_identity := hCo
    coefficient_identity := hCc
    infinite := fun length entries degree B D upper =>
      Classical.choice (exists_residual_infinite_of_formal F entries degree B D upper
        (C length entries degree B D upper) (hCθ length entries degree B D upper)
        (by rw [hCρ length entries degree B D upper]; exact min_le_left _ _)
        (by rw [hCo length entries degree B D upper]; exact min_le_left _ _)
        (hCc length entries degree B D upper)) }, ?_, ?_, ?_⟩
  · exact le_of_eq hFρ.symm
  · exact le_of_eq hFo.symm
  · exact le_of_eq hFf.symm

#print axioms additive_b_slow_coefficients_proof

end Hilbert16.Blueprint.Packages
