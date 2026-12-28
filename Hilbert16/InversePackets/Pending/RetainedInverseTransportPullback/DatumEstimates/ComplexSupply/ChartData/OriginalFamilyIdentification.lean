import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.InterpolationTests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Affine.Output
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.OriginalSelectedCertificate
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.RealReferences
/-! # Original inputs and affine equations in selected packet families -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Set Filter Hilbert16.Blueprint
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The same selected ordinary functions and free logarithms identify the
original complex inputs and finite real jets. Every original affine equation,
including a zero coordinate, holds on the selected complex values and on
its entire real reference.
Source: 04-calculus.tex:223–241,695–745,751–786. -/
theorem original_selected_packet_identification
    {Q : OrdinaryInterpolationRequest n b} (S : OrdinaryInterpolationScheme Q)
    {ι : Type} {oldR R : PacketRequest m n k b}
    (old : ControlledPacketTests F b oldR ι) (points : ι → ℂ)
    (inputs : OrdinaryInterpolationFamilyInput S ι) (U : ControlledOrdinaryInterpolants inputs)
    (certificate : OriginalSelectedCertificate S (fun i => (old.test i).ordinary) inputs U points)
    (test : ι → PacketTest F n b R)
    (freeLog : ∀ i, (test i).path.freeLog = (old.test i).path.freeLog)
    (values : ∀ i, (test i).ordinary.value = (U.completeTest i R.jetOrder).value)
    (references : ∀ i, (test i).ordinary.real_reference = (U.family.test i).real_reference) :
    (∀ i, TestsJetEquivalent Q.lowerOrder (old.test i) (test i) (points i)) ∧
    (∀ i, (test i).input (points i) = (old.test i).input (points i)) ∧
    (∀ i (j : Fin n), (∀ z, (old.test i).ordinary.value z j = 0) →
      (∀ z, (test i).ordinary.value z j = 0) ∧
        (∀ u, (test i).ordinary.real_reference u j = 0)) ∧
    ∀ i (p : ℕ) (M : Fin p → Fin n → ℝ),
      (∀ z, OrdinaryConstraint b M ((old.test i).ordinary.value z)) →
        (∀ z, OrdinaryConstraint b M ((test i).ordinary.value z)) ∧
        (∀ u, OrdinaryConstraint b M (fun j => ((test i).ordinary.real_reference u j : ℂ))) := by
  have constraints : ∀ i (p : ℕ) (M : Fin p → Fin n → ℝ),
      (∀ z, OrdinaryConstraint b M ((old.test i).ordinary.value z)) →
        (∀ z, OrdinaryConstraint b M ((test i).ordinary.value z)) ∧
        (∀ u, OrdinaryConstraint b M (fun j => ((test i).ordinary.real_reference u j : ℂ))) := by
    intro i p M original
    have selected := certificate.constraints i p M original R.jetOrder
    refine ⟨?_, ?_⟩
    · simpa only [values i] using selected
    · have real := completeInterpolation_reference_constraints U i R.jetOrder p M selected
      simpa only [references i, (U.completeTest_original i R.jetOrder).2.1] using real
  refine ⟨?_, ?_, ?_, constraints⟩
  · intro i
    have ordinary := certificate.equivalent i R.jetOrder
    refine ⟨(freeLog i).symm, ?_, ?_⟩
    · rw [values i]
      exact ordinary.1.symm
    · intro a ha j
      rw [references i, ← (U.completeTest_original i R.jetOrder).2.1]
      exact (ordinary.2 a ha j).symm
  · intro i
    unfold PacketTest.input
    rw [freeLog i, values i, (certificate.equivalent i R.jetOrder).1]
  · intro i j zero
    exact AffineSupply.pull_zero_of_constraints (old.test i).ordinary
      (test i).ordinary (constraints i) j zero

end Hilbert16.InversePackets.DatumEstimates
