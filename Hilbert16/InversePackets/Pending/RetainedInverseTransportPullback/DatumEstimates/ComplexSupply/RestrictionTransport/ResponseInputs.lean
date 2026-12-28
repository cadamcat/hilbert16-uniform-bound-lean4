import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.RestrictionTransport.EvaluationRooms
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
/-! # Ordinary inputs of a restricted response

Restriction keeps the entire response family, hence its ordinary tests and
working anchors, as well as its Taylor controls and arbitrary testwise rooms.
Source: 03-separation.tex:78–112; 04-calculus.tex:46–77,185–241;
05-elimination.tex:35–39.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} (D : ProductRoom C) {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι}
  {seed : ∀ i, PacketFlagEvaluation D.core (A.test i)}
  (O : FlagPacketResponse (C := C) A (fun i => D.ofFlagEval (seed i)))

theorem restrictionResponse_source_test_eq :
    ∀ i, ((restrictionResponse D O).family.test i) = O.family.test i := fun _ => rfl

theorem restrictionResponse_ordinary
    (hordinary : ∀ i, (O.family.test i).ordinary = (A.test i).ordinary) :
    ∀ i, ((restrictionResponse D O).family.test i).ordinary = (A.test i).ordinary :=
  hordinary

theorem restrictionResponse_anchor_later
    (hanchor : ∀ i, (A.test i).workingAnchor ≤ (O.family.test i).workingAnchor) :
    ∀ i, (A.test i).workingAnchor ≤
      ((restrictionResponse D O).family.test i).workingAnchor := hanchor

end Hilbert16.InversePackets.DatumEstimates
