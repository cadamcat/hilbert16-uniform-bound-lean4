import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.PreparedShortWindows
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # Short windows for the selected answer data -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

/-- An answer's sweeps fit its own ordinary room and orders. Their short
windows certify columns of the literal reading of the admitted family.
Source: `02-flags.tex:852–876`; `03-separation.tex:149–172`;
`04-calculus.tex:42–64,101–127`. -/
structure PreparedListAnswerData.ShortWindows (S : PreparedListAnswerData V L G) : Prop where
  fits : ∀ a, closure (S.working a).controls.ordinary.larger ⊆ (S.good a).sweeps.near
  orders : ∀ a, (S.good a).sweeps.order ≤ (S.working a).controls.jetOrder ∧
    (S.good a).sweeps.order ≤ (S.working a).controls.taylorOrder
  reply : ∀ a {u : ℕ} (index : Fin (u + 1) → Fin v) (on : S.On a (range index)) (ι : Type)
    (reference : ControlledPacketTests F b (replyReferenceRequest (S.working a).controls (S.reserve a) (S.reserve_nonnegative a)) ι),
    reference.InAngularRooms → V.carrier.Carries reference →
    let A := reference.weaken (refines_replyReference (S.working a).controls (S.reserve_nonnegative a)) rfl
    ∀ seed : ∀ e i, PacketFlagEvaluation (L (index e)).core ((A.withItems ((S.working a).items (index e))).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
      ListReplyWithin ((S.working a).select index) A (fun e => L (index e))
        (fun e => S.cuts a (index e) (S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) seed
        (fun e => G (index e)) (fun _ => (S.good a).sets δ) ((S.working a).controls.safeIntervalLength / 3)

/-- The selected answers carry the same short-window replies when
viewed through their finite answer data. -/
theorem PreparedListAnswers.ShortWindows.answerData {S : PreparedListAnswers V L G}
    (short : S.ShortWindows) : S.answerData.ShortWindows :=
  ⟨short.fits, short.orders, short.reply⟩

/-- Recover the short-window reply of a list from its answer data. -/
theorem PreparedListAnswers.ShortWindows.ofAnswerData {S : PreparedListAnswers V L G}
    (short : S.answerData.ShortWindows) : S.ShortWindows :=
  ⟨short.fits, short.orders, short.reply⟩

#print axioms PreparedListAnswers.ShortWindows.answerData
#print axioms PreparedListAnswers.ShortWindows.ofAnswerData

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
