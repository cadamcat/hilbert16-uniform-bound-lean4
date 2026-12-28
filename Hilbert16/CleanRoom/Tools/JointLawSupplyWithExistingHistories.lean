import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Tools.JointLawFiniteNativeReady
import Hilbert16.CleanRoom.Tools.JointLawSampleOnExistingHistory
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Room complex supply on existing continued evaluations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {data : PacketData C}

/-- An angular evaluated family which the chart of the data carries
may reuse its actual continued histories. Its total real references must respect the identities of
the corresponding ordinary functions.
Sources: 03-separation.tex:91–112,142–172,1211–1287;
04-calculus.tex:34–77,223–241,695–713,751–817. -/
def ExistingSampleHistories (Q : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (data.plan Q).working ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) : Prop :=
  A.InAngularRooms ∧ data.carrier.Carries A ∧
  (∀ i j, (∀ z, (A.test i).ordinary.value z j = 0) →
    ∀ u, (A.test i).ordinary.real_reference u j = 0) ∧
  (∀ i d (M : Fin d → Fin n → ℝ),
    (∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) →
    ∀ u, OrdinaryConstraint b M (fun j => ((A.test i).ordinary.real_reference u j : ℂ))) ∧
  ∃ (supply : PacketPathSupply C data) (history : ι → supply.History),
    AvailabilityLabelGrowth supply data.uniform_forward_anchors.growthBound ∧
    ∀ i, (supply.state (history i)).request = (data.plan Q).working ∧
      HEq ((supply.state (history i)).family.test ()) (A.test i) ∧
      ((supply.state (history i)).evaluation ()).lift = (E i).lift

/-- Admit the original offers together with the angular evaluations
already carried by continued histories. -/
def evaluationRoomsWithExistingHistories (V : DatumEvaluationRooms C data) : DatumEvaluationRooms C data where
  accepts Q ι A E := V.accepts Q ι A E ∨ ExistingSampleHistories Q A E

end Hilbert16.CleanRoom.JointGrowth
