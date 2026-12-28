import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAppendRequests
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The short windows on an earlier trial admission

Only the fixed answer and its literal reading at the given reserve
are needed for the paired columns.
Source: `04-calculus.tex:42–77,101–127,223–241,795–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

/-- Read the same selected short windows on the literal working cut of a
family admitted at a larger reserve.
Source: `04-calculus.tex:42–77,223–241,407–429`. -/
theorem PreparedListAnswerData.ShortWindows.reply_at_larger_reserve {S : PreparedListAnswerData V L G}
    (short : S.ShortWindows) (a : S.Answer)
    {u : ℕ} (index : Fin (u + 1) → Fin v) (on : S.On a (range index))
    {ι : Type} {larger : ℝ} (nonnegative : 0 ≤ larger) (enough : S.reserve a ≤ larger)
    (reference : ControlledPacketTests F b (replyReferenceRequest (S.working a).controls larger nonnegative) ι)
    (angular : reference.InAngularRooms) (carried : V.carrier.Carries reference) :
    let A := reference.weaken (refines_replyReference (S.working a).controls nonnegative) rfl
    ∀ (seed : ∀ e i, PacketFlagEvaluation (L (index e)).core ((A.withItems ((S.working a).items (index e))).test i)),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
        ListReplyWithin ((S.working a).select index) A (fun e => L (index e))
          (fun e => S.cuts a (index e) (S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) seed
          (fun e => G (index e)) (fun _ => (S.good a).sets δ) ((S.working a).controls.safeIntervalLength / 3) := by
  let W := (S.working a).controls
  have fit : (replyReferenceRequest W (S.reserve a) (S.reserve_nonnegative a)).Refines
      (replyReferenceRequest W larger nonnegative) :=
    ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
      fun _ h => h, Subset.rfl, le_rfl, le_rfl, add_le_add_right enough _, Subset.rfl, Subset.rfl, fun _ h => h⟩
  have reply := short.reply a index on ι (reference.weaken fit rfl)
    (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular)
    (CarriedFamily.weaken carried fit (fun _ => rfl))
  dsimp only at reply
  rw [family_weaken_trans reference (refines_replyReference (S.working a).controls (S.reserve_nonnegative a))
    fit rfl rfl] at reply
  exact reply

#print axioms PreparedListAnswerData.ShortWindows.reply_at_larger_reserve

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
