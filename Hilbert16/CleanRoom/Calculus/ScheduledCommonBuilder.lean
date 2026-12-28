import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FittedListedMemberData
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PreparedCentralTrialData
import Hilbert16.CleanRoom.Calculus.PreparedCentralWorkingBuilder
import Hilbert16.CleanRoom.Calculus.PreparedSquareSelectedSolve
import Hilbert16.CleanRoom.Calculus.PreparedSweepsOnSelectedSlot
import Hilbert16.CleanRoom.Calculus.RawTerminal
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.ScheduledCommonEquations
import Hilbert16.CleanRoom.Calculus.ScheduledCommonPrograms
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledListReservations
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListPower
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolPayment
import Hilbert16.CleanRoom.Calculus.ScheduledTrialInitial
import Hilbert16.CleanRoom.Calculus.ScheduledTrialInput
import Hilbert16.CleanRoom.Calculus.ScheduledTrialPrices
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SheetReads
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedListConstants
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.SolvedTerminalSeamMargin
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.Retest.FormalArray
/-! # The common trials of a solved list

Fix the member settings before taking the band ceilings. For each
active part, compute the joint old demand and use its precision
controls for the same fitted trial on the common ordinary region.
Source: `04-calculus.tex:34–77,199–241,494–537,795–869,927–939,1011–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Route
open Hilbert16.InversePackets.DatumEstimates Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {weight : ℝ} {choice : PreparedSquareSheetSelection (S := S) V weight}
  {K : PacketCore Tag F (n + q) (Fin.append b u)} {cut : PacketRestriction S.context K}
  {old : Fin v → FrameAtom K} {near : Set (ComplexSpace (n + q))}
  {p t : ℝ} {low : 2 < p} {high : p ≤ V.power}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}

variable {C' : PacketCore choice.sheets.graph.Lift F n b} {V' : ServedChart C'}

set_option maxHeartbeats 5500000 in
theorem commonTrialBuilder (weight0 : 0 ≤ weight)
    (fixed : CommonFrameRooms V near) (oldEquations : CommonEquationSelections S V)
    (children : HasCommonChildren ((V.atPower p low high).restrict cut) old)
    (H : ScheduledTrialInput ((V.atPower p low high).restrict cut) old)
    (X : SolvedMembers choice.sheets.graph old C')
    (equations : Fin q → Fin v) (ctx : Fin v)
    (atlas : ∀ i, (old (equations i)).core.toPacketAtlas = (P.equation i).toPacketAtlas)
    (room : ProductRoom S.context) (context : (old ctx).core = room.core)
    (slot : choice.sheets.RoomSlot choice.sheets.wideSheetRoom V'.chart)
    (marks : V'.mark = fun φ sign j => pathMark choice.sheets.old S.context.firstBand φ sign j)
    (powerFit : V'.power ≤ choice.sheets.outer) (below : V'.power < t) (less : t < p) :
    let tlow := V'.room.trans below
    let trial := H.answers.atPower tlow less.le
    ∃ (growth : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v) (A : TrialPrices m k v b),
      (∀ e Q Q', Q.SameGrowthShape Q' → growth e Q = growth e Q') ∧
      (SymbolKeepsEntry (contextSymbols S) → kept.PreservesEntry k b) ∧
      CommonTrialBuilder (V := V.atPower t tlow (less.le.trans high)) (cut := cut)
        trial choice.sheets X V' growth kept A := by
  intro tlow trial
  obtain ⟨ρ, _, positive, _, _, _, seams, margin⟩ := exists_solved_terminal_margin_with_seams choice.terminal
  have background (sign : Bool) (j : Fin m) : C'.background sign j j =
      (choice.sheets.graph.atDepth sign j.castSucc).pullback choice.sheets.graph.erase
        (S.context.background sign j j) := by
    rw [← X.background ctx]
    change (choice.sheets.graph.atDepth sign j.castSucc).pullback choice.sheets.graph.erase
      ((old ctx).core.background sign j j) = _
    rw [(old ctx).background_frame, cut.background]
  have firstMarks (φ : ℂ → Fin k → ℂ) (sign sign' : Bool) (j : Fin m) (first : j.val = 0) :
      V'.mark φ sign j = V'.mark φ sign' j := by
    rw [marks]
    exact sheetGraph_firstPathMarks choice.sheets φ sign sign' j first
  obtain ⟨M, η, η0, regular⟩ := exists_solved_settings cut (X.withOperandRoot true)
  obtain ⟨A, sweepRooms, prepares⟩ :=
    commonPrograms weight0 fixed oldEquations children X equations ctx atlas slot marks powerFit below less
      positive seams trial (H.short.atPower tlow less.le) M
  obtain ⟨growth, kept, shape, entries, build⟩ :=
    preparedCentralBuilder_atSettings (V := V.atPower t tlow (less.le.trans high)) (frameCut := cut)
      trial choice.sheets X V' (fun _ Q => max Q.jetOrder Q.taylorOrder) (H.short.atPower tlow less.le) ρ
      H.shape equations ctx atlas room context choice.mark marks background slot firstMarks positive margin
      (bounded := true) True A.cost True M η0 regular A.area A.area sweepRooms
  refine ⟨growth, kept, A, shape, entries, fun part active items => ?_⟩
  obtain ⟨need, level, powers, holds, atControls⟩ :=
    build part active (A.ceiling active) (A.ceiling_le active) items
  refine ⟨need, level, powers, holds, fun controls => ?_⟩
  obtain ⟨cap, order, _, above, floor, floor0, select⟩ :=
    atControls (some controls) (prepares (some controls))
  exact ⟨order, floor, floor0, select.narrow id above⟩

#print axioms commonTrialBuilder

end Hilbert16.CleanRoom.Series
