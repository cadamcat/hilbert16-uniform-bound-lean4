import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.ScheduledAdmissionWindows
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledUniformFloors
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAppendRequests
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The recorded precision on a longer admission

A longer reference first restricts to the admission of the old list.
Its Taylor control and angles give a quantitative class there. The
resulting reading on the working family has the original source floor.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,407–432,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {S : PreparedListAnswerData V L G}

theorem FullFloor.reply_at_larger_reserve {a : S.Answer} {part : Set (Fin v)} {r : ℝ} {pos : 0 < r}
    (paid : S.FullFloor a part r pos)
    {u : ℕ} (index : Fin (u + 1) → Fin v) (on : S.On a (range index)) (active : range index ⊆ part)
    {ι : Type} {larger : ℝ} (nonnegative : 0 ≤ larger) (enough : S.reserve a ≤ larger)
    (reference : ControlledPacketTests F b (replyReferenceRequest (S.working a).controls larger nonnegative) ι)
    (angular : reference.InAngularRooms) (carried : V.carrier.Carries reference) :
    let A := reference.weaken (refines_replyReference (S.working a).controls nonnegative) rfl
    ∀ (seed : ∀ e i, PacketFlagEvaluation (L (index e)).core ((A.withItems ((S.working a).items (index e))).test i)),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
        ∃ J : OwnEstimates ((S.working a).select index) A (fun e => L (index e)),
          (∀ e, r ≤ (J.bounds e).sourcePrecision) ∧
          ListReplyWithinAt ((S.working a).select index) A (fun e => L (index e))
            (fun e => S.cuts a (index e) (S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) seed
            (fun e => G (index e)) (fun _ => (S.good a).sets δ) ((S.working a).controls.safeIntervalLength / 3) J := by
  let W := (S.working a).controls
  have fit : (replyReferenceRequest W (S.reserve a) (S.reserve_nonnegative a)).Refines
      (replyReferenceRequest W larger nonnegative) :=
    ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
      fun _ h => h, Subset.rfl, le_rfl, le_rfl, add_le_add_right enough _, Subset.rfl, Subset.rfl, fun _ h => h⟩
  have rooms : (reference.weaken fit rfl).InAngularRooms := ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular
  have carries : V.carrier.Carries (reference.weaken fit rfl) := CarriedFamily.weaken carried fit (fun _ => rfl)
  obtain ⟨family, within⟩ := ScheduledFamilyBounds.exists_contains rooms carries.taylor
  have reply := paid family index on active ι (reference.weaken fit rfl) within rooms carries
  dsimp only at reply
  rw [family_weaken_trans reference (refines_replyReference (S.working a).controls (S.reserve_nonnegative a))
    fit rfl rfl] at reply
  exact reply

#print axioms FullFloor.reply_at_larger_reserve

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
