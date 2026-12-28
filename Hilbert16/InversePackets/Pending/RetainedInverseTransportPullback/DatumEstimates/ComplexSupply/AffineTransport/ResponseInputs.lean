import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Affine.Tests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.ResponseTaylorControl
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Ordinary
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Responses
/-! # Ordinary inputs of responses under an affine change

The inverse ordinary change recovers the original ordinary tests from a
response to the pushed family. Working anchors are copied, and pushing the
output tests gives the literal source tests, retaining arbitrary source rooms.
Source: 03-separation.tex:78–112; 04-calculus.tex:46–77,185–241.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
  {b c : Space n} {C : PacketCore Tag F n b}
  (L : Space n ≃L[ℝ] Space n) {W : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F c (pullRequest b c L W) ι}
  {seed : ∀ i, PacketFlagEvaluation (affineCore b c L C) (A.test i)}
  (O : FlagPacketResponse (pushControlled b c L A)
    (fun i => pushFlagEvaluation b c L (seed i)))

theorem pullResponse_ordinary
    (hordinary : ∀ i, (O.family.test i).ordinary =
      ((pushControlled b c L A).test i).ordinary) :
    ∀ i, ((pullResponse b c L O).family.test i).ordinary = (A.test i).ordinary := by
  intro i
  change affineOrdinaryTest b c L (O.family.test i).ordinary = _
  rw [hordinary i]
  exact AffineSupply.affineOrdinaryTest_affineOrdinaryTest_symm L (A.test i).ordinary

theorem pullResponse_anchor_later
    (hanchor : ∀ i, ((pushControlled b c L A).test i).workingAnchor ≤
      (O.family.test i).workingAnchor) :
    ∀ i, (A.test i).workingAnchor ≤
      ((pullResponse b c L O).family.test i).workingAnchor := hanchor

theorem pullResponse_source_test_eq :
    ∀ i, pushPacketTest b c L ((pullResponse b c L O).family.test i) = O.family.test i :=
  fun i => AffineSupply.pushPacketTest_pullPacketTest L (O.family.test i)

theorem pullResponse_source_rooms
    (room : PacketTest F n b W → Prop) (hroom : ∀ i, room (O.family.test i)) :
    ∀ i, room (pushPacketTest b c L ((pullResponse b c L O).family.test i)) := by
  intro i
  rw [pullResponse_source_test_eq L O i]
  exact hroom i

/-- The original input Taylor control serves the recovered ordinary tests on
the smaller output regions and after the later anchors.
Source: 03-separation.tex:78–112; 04-calculus.tex:46–77,185–241. -/
def pullResponseTaylorControl
    (hordinary : ∀ i, (O.family.test i).ordinary =
      ((pushControlled b c L A).test i).ordinary)
    (hanchor : ∀ i, ((pushControlled b c L A).test i).workingAnchor ≤
      (O.family.test i).workingAnchor)
    {M : ℕ} (H : OrdinaryTaylorControl A M) :
    OrdinaryTaylorControl (pullResponse b c L O).family M :=
  responseTaylorControl_of_inputs (pullResponse b c L O)
    (pullResponse_ordinary L O hordinary) (pullResponse_anchor_later L O hanchor) H

end Hilbert16.InversePackets.DatumEstimates
