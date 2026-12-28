import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.RequestRooms.AngularRooms
/-! # The selected scalar reply on a covered ordinary room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

/-- The selected list answer reads a scalar on any room whose larger part it
covers. The tested paths and ordinary values stay the same when transported
to the answer's ordinary room and back.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:46–77,795–869`. -/
theorem PreparedListAnswers.scalarReplyOnCoveredRoom
    (S : PreparedListAnswers V L G)
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)
    (a : S.Answer) (e : Fin v) (on : S.On a {e}) (O : OrdinaryRoom n b)
    (large : O.larger ⊆ (S.working a).controls.ordinary.larger) (ι : Type)
    (B : ControlledPacketTests F b
      (replyReferenceRequest (((S.working a).member e).withRoom O) (S.reserve a) (S.reserve_nonnegative a)) ι)
    (angular : B.InAngularRooms) (carried : V.carrier.Carries B) :
    let A := B.weaken
      (refines_replyReference (((S.working a).member e).withRoom O) (S.reserve_nonnegative a)) rfl
    ∀ seed : ∀ i, PacketFlagEvaluation (L e).core (A.test i),
      ScalarReply A ((S.cuts a e on).onRoom O) seed (G e) := by
  dsimp only
  intro seed
  let controls := (S.working a).controls
  let W := (S.working a).member e
  let A := B.weaken (refines_replyReference (W.withRoom O) (S.reserve_nonnegative a)) rfl
  let within := PacketFamilyOrdinaryRange.of_box_subset B controls.ordinary large
  let full := packetFamilyOnOrdinaryRoom B controls.ordinary within
  let wide : ControlledPacketTests F b (S.admission a) ι := full.withItems controls
  have held : V.carrier.Carries wide :=
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  have single : S.On a (range fun _ : Fin 1 => e) :=
    S.on_subset a _ _ (range_subset_iff.mpr fun _ => mem_singleton e) on
  let readWide := (wide.weaken (refines_replyReference controls (S.reserve_nonnegative a)) rfl).withItems W
  let flags (i : ι) : PacketFlagEvaluation (L e).core (readWide.test i) := { seed i with }
  have reply := (S.reply a (fun _ : Fin 1 => e) single ι wide angular held
    (fun _ => flags) (fun _ _ _ => rfl) 1 one_pos).member 0
  have back : PacketFamilyOrdinaryRange readWide O := PacketFamilyOrdinaryRange.of_box_subset A O Subset.rfl
  exact reply.onOrdinaryRoom (shape e) back

#print axioms PreparedListAnswers.scalarReplyOnCoveredRoom

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
