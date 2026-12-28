import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BoundedPreparedMemberRepliesAtCommonReserve
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.FittedListedMemberData
import Hilbert16.CleanRoom.Calculus.ListedCleanupMember
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.PreparedCentralTrialData
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.PreparedSquareSelectedSolve
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListPower
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledSuccessorWindows
import Hilbert16.CleanRoom.Calculus.ScheduledTrialInput
import Hilbert16.CleanRoom.Calculus.ScheduledUniformPower
import Hilbert16.CleanRoom.Calculus.SelectedBoundedPreparedReplies
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetReads
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedTerminalSeamMargin
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServiceTrialOrder
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Admitted sheet trials for every occurrence of the old list

Each cleanup is read from the actual old occurrence at the evaluated
power. Use a smaller power for the two sheet trials. The controls
of the trial chart and of the cleanup chart come from one order
schedule on the original graph.
Source: `04-calculus.tex:34–77,199–241,494–537,795–869,927–939,1077–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Series
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {weight : ℝ} {choice : PreparedSquareSheetSelection (S := S) V weight}
  {K : PacketCore Tag F (n + q) (Fin.append b u)} {cut : PacketRestriction S.context K}
  {old : Fin v → FrameAtom K} {order : ℕ} {near : ℕ → Set (ComplexSpace (n + q))}
  {p t : ℝ} {low : 2 < p} {high : p ≤ V.power}
  {C' : PacketCore choice.sheets.graph.Lift F n b} {V' : ServedChart C'}

set_option maxHeartbeats 5500000 in
theorem SuccessorWindows.trialClasses (W : SuccessorWindows choice) (weight0 : 0 ≤ weight)
    (H : ScheduledTrialInput ((V.atPower p low high).restrict cut) old)
    (X : SolvedMembers choice.sheets.graph old C')
    (equations : Fin q → Fin v) (ctx : Fin v)
    (atlas : ∀ i, (old (equations i)).core.toPacketAtlas = (P.equation i).toPacketAtlas)
    (slot : choice.sheets.RoomSlot choice.sheets.wideSheetRoom V'.chart)
    (marks : V'.mark = fun φ sign j => pathMark choice.sheets.old S.context.firstBand φ sign j)
    (powerFit : V'.power ≤ choice.sheets.outer) (below : V'.power < t) (less : t < p)
    {ρ : ℝ} (positive : 0 < ρ) (seams : LimitSeamsWithin P ρ) :
    let tlow := V'.room.trans below
    let trial := H.answers.atPower tlow less.le
    ∀ schedule : Option (ScheduledReplyControls ((V.atPower t tlow (less.le.trans high)).restrict cut)),
      PreparedCentralPreparationsWithRepliesAndReserveBy (V := V.atPower t tlow (less.le.trans high))
        (frameCut := cut) trial (short := H.short.atPower tlow less.le) choice.sheets X V'
        (fun _ Q => max Q.jetOrder Q.taylorOrder) ρ equations ctx True true (scheduled := schedule) := by
  intro tlow trial schedule
  let raised := max V.order (m + 6)
  obtain ⟨depth, cap, cap0, serve⟩ := W.previous.2
  have atPower (r : ℝ) (r0 : 2 < r) (rTop : r ≤ V.power) (J : ℕ) (large : V.order ≤ J) (B : ℕ) :
      ∃ (room : Set (ComplexSpace (n + q))) (jets : ℕ), IsOpen room ∧
        Blueprint.complexify (Fin.append b u) ∈ room ∧
        ∀ Q : PacketRequest m (n + q) k (Fin.append b u), Q.jetOrder ≤ B → Q.taylorOrder ≤ B →
          (∀ j, Q.maximumJoinEpsilon j ≤ cap B j) →
          WindowServesRoomsWith V.chart V.mark J r room depth jets Q := by
    obtain ⟨room, jets, area, read⟩ := serve B
    exact ⟨room, jets, area.opened, area.contains, fun Q jet taylor angle =>
      (read r r0 rTop Q jet taylor angle).raiseTrialOrder large⟩
  have root : NativeWindowFrameClasses V.toWideChart choice.sheets.old choice.sheets.order
      choice.sheets.power depth := by
    rw [choice.mark, choice.power]
    exact nativeWindowFrameClasses_of_boundedOrderService cap cap0
      (atPower V.power V.room le_rfl _ choice.order)
  have cleanup : NativeWindowFrameClasses V.toWideChart V.mark raised p depth :=
    nativeWindowFrameClasses_of_boundedOrderService cap cap0 (atPower p low high _ (le_max_left _ _))
  let pick (e : Fin v) (i : CleanupMember q (X.clean e)) := i.oldIndex e equations
  have positiveAt (e : Fin v) (i : CleanupMember q (X.clean e)) :
      (old (pick e i)).core.tree.array.IsPositive := by
    change (old (i.oldIndex e equations)).core.toPacketAtlas.tree.array.IsPositive
    rw [i.oldIndex_atlas (S := S) e equations atlas]
    exact i.positive (S := S) _ (X.positive e)
  choose D paths read data carried using fun e i => H.cleanup (pick e i) (positiveAt e i)
  exact exists_boundedPreparedMemberRepliesAtCommonReserve_byClass_belowOldPower_of_cleanupAtlases_withReserveBound
    (V := V.atPower t tlow (less.le.trans high)) (frameCut := cut) trial choice.sheets X V'
    (fun Q => max Q.jetOrder Q.taylorOrder) (fun N d => cap (max N d)) (fun N d => cap0 (max N d))
    (H.short.atPower tlow less.le) choice.reads S.contextData.regime choice.mark
    (order := raised) (le_max_right _ _) positive seams weight0 root W.native cap cap0 (fun _ _ => rfl)
    (atPower t tlow (less.le.trans high) _ (le_max_left _ _)) less cleanup slot powerFit below marks equations
    (fun e i => (old (pick e i)).core) (fun e i => i.oldIndex_atlas (S := S) e equations atlas)
    D paths (fun e i => (read e i).toClasses)
    True (fun _ => read) data
    (fun e i _ {_} _ held => (carried e i).carries held)
    (fun e i => (old (pick e i)).background_frame.trans (cut.background.trans V.background.symm))
    (fun e i => (old (pick e i)).logarithm_frame.trans (cut.logarithm.trans V.logarithm.symm)) ctx schedule

#print axioms SuccessorWindows.trialClasses

end Hilbert16.CleanRoom.Route
