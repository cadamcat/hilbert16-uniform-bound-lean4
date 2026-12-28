import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.OldAnswerReads
import Hilbert16.CleanRoom.Calculus.PaidEnteringOldReply
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.RejoinedTrialReadingCut
import Hilbert16.CleanRoom.Calculus.ScheduledAdmissionWindows
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # The prepared old reply on rejoined columns -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
  Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m n k b → ℝ} (law : PreparedListAnswerData V L g)
  {a : law.Answer} {ι : Type} {reserve : ℝ} {reserve0 : 0 ≤ reserve}

/-- After rejoining the earlier trial family, read the selected answer at
its literal working cut, with the original terms and short windows.
Source: `03-separation.tex:91–124,149–172`; `04-calculus.tex:42–77,101–127`. -/
theorem preparedReplyWithin_on_reservedRejoin (short : law.ShortWindows)
    {A : ControlledPacketTests F b (replyReferenceRequest (law.working a).controls reserve reserve0) ι}
    (D : RejoinedTrialData A) (enough : law.reserve a ≤ reserve)
    (angular : D.family.InAngularRooms) (carried : V.carrier.Carries A)
    {w : ℕ} (index : Fin (w + 1) → Fin v) (on : law.On a (range index)) :
    let fit := refines_replyReference (law.working a).controls reserve0
    let B := (D.readingCut (reserve0 := reserve0) fit).family
    ∀ (seed : ∀ e i, PacketFlagEvaluation (L (index e)).core ((B.withItems ((law.working a).items (index e))).test i)),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
      ListReplyWithin ((law.working a).select index) B (fun e => L (index e))
        (fun e => law.cuts a (index e) (law.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on))
        seed (fun e => g (index e)) (fun _ => (law.good a).sets δ) ((law.working a).controls.safeIntervalLength / 3) := by
  exact short.reply_at_larger_reserve a index on reserve0 enough D.family angular (D.carries V.carrier carried)

/-- One seed of the original frame gives joint estimates and safe columns
on the literal read of the prepared rejoin. The estimates use the same
source cutoffs, working items and chart marks as the joint short reply.
Source: `04-calculus.tex:42–77,101–127,223–241,1077–1086`. -/
theorem exists_old_safe_reply_on_preparedRejoin (short : law.ShortWindows)
    {A : ControlledPacketTests F b (replyReferenceRequest (law.working a).controls reserve reserve0) ι}
    (D : RejoinedTrialData A) (enough : law.reserve a ≤ reserve)
    (angular : D.family.InAngularRooms) (carried : V.carrier.Carries A)
    {w : ℕ} (index : Fin (w + 1) → Fin v) (on : law.On a (range index))
    {K : PacketCore Tag F n b} (background : K.background = C.background) (logarithm : K.logarithm = C.logarithm)
    (E : ∀ i, PacketFlagEvaluation K
      ((A.weaken (refines_replyReference (law.working a).controls reserve0) rfl).test i))
    {δ : ℝ} (δ0 : 0 < δ) :
    let fit := refines_replyReference (law.working a).controls reserve0
    let B := (D.readingCut (reserve0 := reserve0) fit).family
    ∃ J : OwnEstimates ((law.working a).select index) B (fun e => L (index e)),
      (∀ e i, (J.evaluation e i).lift = (E i).lift) ∧
      (∀ e Q, Q.Refines ((law.working a).member (index e)) →
        PacketLabelGrowth (B.withItems ((law.working a).items (index e))) (J.evaluation e) Q (g (index e) Q)) ∧
      ∃ far : RateThreshold m, CommonFar B far ∧
        (∀ i z, ForwardTarget B far i z → J.threshold.Ready (B.test i).path z.re) ∧
        ∀ e i (u : ℝ), (B.test i).geometry.commonStart < u → ForwardTarget B far i u →
          GoodWindows (B.test i) (law.working a).controls.collarWindowConstant
            (Icc (u - (law.working a).controls.safeIntervalLength / 3)
              (u + (law.working a).controls.safeIntervalLength / 3))
            (packetRealSourcePath (B.test i)) ((law.good a).sets δ) u →
          SafeColumn (J.evaluation e i) (J.bounds e).threshold (J.bounds e).constant u := by
  let fit := refines_replyReference (law.working a).controls reserve0
  let read := D.readingCut (reserve0 := reserve0) fit
  let seeds := listSeeds (W := (law.working a).select index) (fun e => L (index e))
    background logarithm (A := read.family) (read.seed E)
  obtain ⟨J, lifts, _, _, _, grow, far, common, ready, safe⟩ :=
    preparedReplyWithin_on_reservedRejoin law short D enough angular carried index on
      seeds (fun _ _ _ => rfl) δ δ0
  exact ⟨J, lifts, grow, far, common, ready, safe⟩

#print axioms preparedReplyWithin_on_reservedRejoin
#print axioms exists_old_safe_reply_on_preparedRejoin

end Hilbert16.CleanRoom.Series
