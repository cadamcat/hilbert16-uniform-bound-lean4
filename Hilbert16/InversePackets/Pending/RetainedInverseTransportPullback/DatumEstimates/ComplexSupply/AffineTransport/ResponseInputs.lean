import Hilbert16.OrdinaryPacketPackages.Affine.Responses
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Affine.Tests
/-! # Ordinary inputs of responses under an affine change

The inverse ordinary change recovers the original ordinary tests from a
response to the pushed family. Working anchors are copied, and pushing the
output tests gives the literal source tests, retaining arbitrary source rooms.
Source: 03-separation.tex:78–112; 04-calculus.tex:46–77,185–241.
-/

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

end Hilbert16.InversePackets.DatumEstimates
