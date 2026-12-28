import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedSheetReference
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The fitted solved answer of a prepared old list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
  {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  {G : LiftedImplicitGraph S R B} {C' : PacketCore G.Lift F n b}

/-- One solved answer over a selected prepared old answer. The cuts
use the canonical root members and the reply uses the chosen reserve.
Source: `04-calculus.tex:34–77,101–127,223–241,1077–1086`. -/
structure ScheduledFittedAnswer (law : PreparedListAnswerData (V.restrict frameCut) old g)
    (X : SolvedMembers G old C') (V' : ServedChart C') (growth : Fin v → PacketRequest m n k b → ℝ)
    (kept : KeptItems m v) (near : Set (ComplexSpace n)) extends
    RootSolvedAnswerPlanFor X law.working law.On true near kept where
  reserve : ℝ
  nonnegative : 0 ≤ reserve
  sweeps : CurveSweeps V'.chart (law.good old).index
  sweepRoom : near ⊆ sweeps.near
  sweepOrder : sweeps.order ≤ jets
  sourceFloor : ℝ
  reply : ∀ {w : ℕ} (index : Fin (w + 1) → Fin v) (on : range index ⊆ part) (ι : Type)
    (A : ControlledPacketTests F b working.controls ι), A.InAngularRooms → V'.carrier.Carries A →
    SheetPreparedAdmission A reserve →
    let members := X.withOperandRoot true
    let lists := solvedLists members kept
    ∀ seed : ∀ e i, PacketFlagEvaluation (members.atom lists (index e)).core
      ((A.withItems (working.items (index e))).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
        ∃ estimates : OwnEstimates (working.select index) A (fun e => members.atom lists (index e)),
        (∀ e, sourceFloor ≤ (estimates.bounds e).sourcePrecision) ∧
        ListReplyWithinAt (working.select index) A (fun e => members.atom lists (index e))
          (fun e => (closed (index e) (on (mem_range_self e))).cuts working.controls)
          seed (fun e => growth (index e)) (fun _ => (⟨(law.good old).index, (law.good old).finite, sweeps⟩ :
            GoodSweeps V'.chart).sets δ) (working.controls.safeIntervalLength / 3) estimates

namespace ScheduledFittedAnswer

variable {law : PreparedListAnswerData (V.restrict frameCut) old g} {X : SolvedMembers G old C'}
  {V' : ServedChart C'} {growth : Fin v → PacketRequest m n k b → ℝ}
  {kept : KeptItems m v} {near : Set (ComplexSpace n)}

/-- The good sets of the selected solved answer are its own pulled sweeps. -/
def good (a : ScheduledFittedAnswer law X V' growth kept near) : GoodSweeps V'.chart :=
  ⟨(law.good a.old).index, (law.good a.old).finite, a.sweeps⟩

theorem sweeps_fit (a : ScheduledFittedAnswer law X V' growth kept near) :
    closure a.working.controls.ordinary.larger ⊆ a.good.sweeps.near ∧
      a.good.sweeps.order ≤ a.working.controls.jetOrder ∧ a.good.sweeps.order ≤ a.working.controls.taylorOrder :=
  ⟨a.follows.close.trans a.sweepRoom, a.sweepOrder.trans a.follows.jets_le, a.sweepOrder.trans a.follows.taylor_le⟩

/-- The literal cut of the earlier admission keeps the floor of the
selected solved estimates and their short windows. -/
theorem replyAtEarlierWithFloor (a : ScheduledFittedAnswer law X V' growth kept near)
    {w : ℕ} (index : Fin (w + 1) → Fin v) (on : range index ⊆ a.part) (ι : Type)
    (reference : ControlledPacketTests F b (replyReferenceRequest a.working.controls a.reserve a.nonnegative) ι)
    (rooms : reference.InAngularRooms) (carried : V'.carrier.Carries reference) :
    let A := reference.weaken (refines_replyReference a.working.controls a.nonnegative) rfl
    let members := X.withOperandRoot true
    let lists := solvedLists members kept
    ∀ seed : ∀ e i, PacketFlagEvaluation (members.atom lists (index e)).core
      ((A.withItems (a.working.items (index e))).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
        ∃ estimates : OwnEstimates (a.working.select index) A (fun e => members.atom lists (index e)),
        (∀ e, a.sourceFloor ≤ (estimates.bounds e).sourcePrecision) ∧
        ListReplyWithinAt (a.working.select index) A (fun e => members.atom lists (index e))
          (fun e => (a.closed (index e) (on (mem_range_self e))).cuts a.working.controls)
          seed (fun e => growth (index e)) (fun _ => a.good.sets δ) (a.working.controls.safeIntervalLength / 3) estimates := by
  intro A members lists seed lifts δ positive
  let fit := refines_replyReference a.working.controls a.nonnegative
  have inside : A.InAngularRooms := ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) rooms
  have carried' : V'.carrier.Carries A := CarriedFamily.weaken carried fit (fun _ => rfl)
  exact a.reply index on ι A inside carried' (SheetPreparedAdmission.of_weaken a.nonnegative fit rooms carried.tuned) seed lifts δ positive

/-- The selected solved reply reads the literal cut of its earlier
admission, with its own cuts and short windows. -/
theorem replyAtEarlier (a : ScheduledFittedAnswer law X V' growth kept near)
    {w : ℕ} (index : Fin (w + 1) → Fin v) (on : range index ⊆ a.part) (ι : Type)
    (reference : ControlledPacketTests F b (replyReferenceRequest a.working.controls a.reserve a.nonnegative) ι)
    (rooms : reference.InAngularRooms) (carried : V'.carrier.Carries reference) :
    let A := reference.weaken (refines_replyReference a.working.controls a.nonnegative) rfl
    let members := X.withOperandRoot true
    let lists := solvedLists members kept
    ∀ seed : ∀ e i, PacketFlagEvaluation (members.atom lists (index e)).core
      ((A.withItems (a.working.items (index e))).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
        ListReplyWithin (a.working.select index) A (fun e => members.atom lists (index e))
          (fun e => (a.closed (index e) (on (mem_range_self e))).cuts a.working.controls)
          seed (fun e => growth (index e)) (fun _ => a.good.sets δ) (a.working.controls.safeIntervalLength / 3) := by
  intro A members lists seed lifts δ positive
  obtain ⟨estimates, _, read⟩ := a.replyAtEarlierWithFloor index on ι reference rooms carried seed lifts δ positive
  exact ⟨estimates, read⟩

#print axioms ScheduledFittedAnswer.sweeps_fit
#print axioms ScheduledFittedAnswer.replyAtEarlierWithFloor
#print axioms ScheduledFittedAnswer.replyAtEarlier

end ScheduledFittedAnswer

abbrev PreparedFittedSolvedAnswer (law : PreparedListAnswers (V.restrict frameCut) old g)
    (X : SolvedMembers G old C') (V' : ServedChart C') (growth : Fin v → PacketRequest m n k b → ℝ)
    (kept : KeptItems m v) (near : Set (ComplexSpace n)) :=
  ScheduledFittedAnswer law.answerData X V' growth kept near

end Hilbert16.CleanRoom.Series
