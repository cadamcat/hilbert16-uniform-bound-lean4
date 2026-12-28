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
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ListedCleanupMember
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedCentralTrialData
import Hilbert16.CleanRoom.Calculus.PreparedSquareSelectedSolve
import Hilbert16.CleanRoom.Calculus.PreparedSweepsOnSelectedSlot
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.ScheduledChildSelection
import Hilbert16.CleanRoom.Calculus.ScheduledCommonChildren
import Hilbert16.CleanRoom.Calculus.ScheduledCommonEquations
import Hilbert16.CleanRoom.Calculus.ScheduledCommonFar
import Hilbert16.CleanRoom.Calculus.ScheduledCommonFrame
import Hilbert16.CleanRoom.Calculus.ScheduledCommonRoot
import Hilbert16.CleanRoom.Calculus.ScheduledCommonSweeps
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledMemberClass
import Hilbert16.CleanRoom.Calculus.ScheduledMemberPayment
import Hilbert16.CleanRoom.Calculus.ScheduledMemberProgram
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledTrialPrices
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetReads
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedListConstants
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServiceTrialOrder
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Common comparison classes on a regular square

The old chart serves the primary sheet at the smaller power and the
deleted children at the previous power. Intersect the ordinary boxes
before choosing the orders of either reading.
Source: `04-calculus.tex:34–77,223–231,494–537,795–869,927–939,971–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth JointGrowth.ReserveDraft
open Hilbert16.InversePackets.DatumEstimates JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {weight : ℝ} {choice : PreparedSquareSheetSelection (S := S) V weight}
  {K : PacketCore Tag F (n + q) (Fin.append b u)} {cut : PacketRestriction S.context K}
  {old : Fin v → FrameAtom K} {near : Set (ComplexSpace (n + q))}
  {p t : ℝ} {low : 2 < p} {high : p ≤ V.power}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  {C' : PacketCore choice.sheets.graph.Lift F n b} {V' : ServedChart C'}

def HasCommonChildren (V : ServedChart K) (old : Fin v → FrameAtom K) : Prop :=
  ∀ x, (old x).core.tree.array.IsPositive →
    ∃ (D : PacketData (old x).core) (_ : RoomComplexPathSupply (old x).core D) (r : ℝ),
      0 < r ∧ DatumReceipts D ∧ CarriedOn D V.chart V.power ∧ CommonChildSelections D V.mark r

set_option maxHeartbeats 5500000 in
theorem commonPrograms (weight0 : 0 ≤ weight)
    (fixed : CommonFrameRooms V near) (oldEquations : CommonEquationSelections S V)
    (children : HasCommonChildren ((V.atPower p low high).restrict cut) old)
    (X : SolvedMembers choice.sheets.graph old C')
    (equations : Fin q → Fin v) (ctx : Fin v)
    (atlas : ∀ i, (old (equations i)).core.toPacketAtlas = (P.equation i).toPacketAtlas)
    (slot : choice.sheets.RoomSlot choice.sheets.wideSheetRoom V'.chart)
    (marks : V'.mark = fun φ sign j => pathMark choice.sheets.old S.context.firstBand φ sign j)
    (powerFit : V'.power ≤ choice.sheets.outer) (below : V'.power < t) (less : t < p)
    {ρ : ℝ} (positive : 0 < ρ) (seams : LimitSeamsWithin P ρ)
    (law : PreparedListAnswerData ((V.atPower t (V'.room.trans below) (less.le.trans high)).restrict cut) old g)
    (short : law.ShortWindows) (M : ∀ e, MemberSetting (X.withOperandRoot true) e) :
    ∃ A : TrialPrices m k v b,
      (∀ B, ∃ U, IsOpen U ∧ Blueprint.complexify b ∈ U ∧ A.area ⊆ U ∧ SlotSweeps choice.sheets V' U B) ∧
      ∀ scheduled e Wi d,
        PreparedMemberClass (V := V.atPower t (V'.room.trans below) (less.le.trans high))
          (frameCut := cut) law (short := short) choice.sheets X V' (fun _ Q => max Q.jetOrder Q.taylorOrder)
          ρ equations ctx True true A.cost scheduled True A.area A.area e (M e) Wi d := by
  classical
  have roots := choice.sheets.commonMemberRoots weight0 fixed oldEquations choice.mark choice.power
    choice.order positive seams
  obtain ⟨U, openU, inU, sweeps⟩ :=
    choice.sheets.commonSweeps (oldEquations.region fixed.service choice.square) V' slot
  let raised := max V.order (m + 6)
  obtain ⟨real, _, ray, upper, upper0, through⟩ := fixed
  choose jets serve using through
  let pick (e : Fin v) (i : CleanupMember q (X.clean e)) := i.oldIndex e equations
  have positiveAt (e : Fin v) (i : CleanupMember q (X.clean e)) :
      (old (pick e i)).core.tree.array.IsPositive := by
    change (old (i.oldIndex e equations)).core.toPacketAtlas.tree.array.IsPositive
    rw [i.oldIndex_atlas (S := S) e equations atlas]
    exact i.positive (S := S) _ (X.positive e)
  choose D paths rate pos receipts carried select using fun e i => children (pick e i) (positiveAt e i)
  choose room cap opened centre cap0 _ plans using fun e =>
    commonChildPlans (V := V.atPower p low high) (ray := ray) (D := D e)
      (order := raised) (le_max_left _ _) real.opened real.contains upper0
      (fun B => ⟨jets B, serve B p low high⟩) (select e)
  choose zone base op mem base0 image program using fun e =>
    commonMemberProgram (V := V.atPower p low high) (low := V'.room.trans below) (high := less)
      (cut := cut) (clean := X.clean e) law choice.sheets V' e equations short choice.mark choice.reads
      positive roots (order := raised) (le_max_right _ _) (depth := ray) real.opened real.contains upper0
      (fun B => ⟨jets B, fun Q jet taylor small => (serve B t (V'.room.trans below) (less.le.trans high)
        Q jet taylor small).raiseTrialOrder (le_max_left _ _)⟩) slot powerFit below marks
      (fun i => i.oldIndex_atlas (S := S) e equations atlas) (positiveAt e) (D e) (paths e) (receipts e)
      (carried e) (opened e) (centre e) (cap0 e) (pos e) (plans e)
  let A : TrialPrices m k v b :=
    { area := U ∩ ⋂ e, zone e
      opened := openU.inter (isOpen_iInter_of_finite op)
      centre := ⟨inU, mem_iInter.mpr mem⟩
      cost := fun e => memberAngle e equations old ((M e).solvedKept equations ctx) (base e) (rate e)
      positive := fun e => memberAngle_pos _ _ _ _ (base0 e) (pos e)
      same := fun e => memberAngle_same _ _ _ _ _ _ }
  exact ⟨A, fun B => ⟨U, openU, inU, inter_subset_left, sweeps B⟩, fun schedule e Wi d =>
    (program e).atClass (V := V.atPower p low high) (high := less) (X := X) A.opened A.centre (fun _ h => mem_iInter.mp h.2 e)
      (base0 e) (pos e) (image e) ctx (M e) A.cost Wi d (fun _ => le_rfl) schedule⟩

#print axioms commonPrograms

end Hilbert16.CleanRoom.Series
