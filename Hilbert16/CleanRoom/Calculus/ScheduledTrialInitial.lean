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
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FittedListedMemberData
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.NativePreparedSolvedAnswerAssembly
import Hilbert16.CleanRoom.Calculus.PreparedCentralTrialData
import Hilbert16.CleanRoom.Calculus.PreparedCentralWorkingBuilder
import Hilbert16.CleanRoom.Calculus.PreparedFittedSolvedAnswer
import Hilbert16.CleanRoom.Calculus.PreparedSquareSelectedSolve
import Hilbert16.CleanRoom.Calculus.RawTerminal
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledListReservations
import Hilbert16.CleanRoom.Calculus.ScheduledNativeFittedInitial
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListPower
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.Calculus.ScheduledSuccessorWindows
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolPayment
import Hilbert16.CleanRoom.Calculus.ScheduledTrialClasses
import Hilbert16.CleanRoom.Calculus.ScheduledTrialInput
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SheetReads
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.SolvedTerminalSeamMargin
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.Retest.FormalArray
/-! # The finite working requests of the selected graph

The joint demand of the active members is chosen before its source
precision. Only after selecting the old working order and its room do
we fix the ceiling of the new joins. The selected initial request
retains a common bound for the full earlier admission.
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
  {old : Fin v → FrameAtom K} {order : ℕ} {near : ℕ → Set (ComplexSpace (n + q))}
  {p t : ℝ} {low : 2 < p} {high : p ≤ V.power}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}

section Builder

variable {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P}
  {Gx : SheetGraph Xw L weight} {D : PreparedListAnswerData (V.restrict cut) old g}
  {C' : PacketCore Gx.graph.Lift F n b} {V' : ServedChart C'} {X : SolvedMembers Gx.graph old C'}
  {growth : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}

def ScheduledTrialBuilder (D : PreparedListAnswerData (V.restrict cut) old g)
    (Gx : SheetGraph Xw L weight) (X : SolvedMembers Gx.graph old C') (V' : ServedChart C')
    (growth : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v) : Prop :=
  ∀ (part : Set (Fin v)), part.Nonempty → ∀ items : Fin v → PacketRequest m n k b,
    ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ),
      (∀ x, kept.Holds items part x (need x)) ∧
      ∀ controls : ScheduledReplyControls (V.restrict cut),
        ∃ (cap : ℕ → Fin m → ℝ) (readOrder : ℕ → ℕ),
          PreparedCentralWorkingClassWithReserve D Gx X V' (fun _ Q => max Q.jetOrder Q.taylorOrder)
            growth kept part true items need level powers cap readOrder (fun _ => 0) True (some controls)

theorem ScheduledTrialBuilder.initial [NeZero v]
    (build : ScheduledTrialBuilder D Gx X V' growth kept) (measured : D.UniformFloors)
    (R : PacketRequest m n k b) :
    let data := scheduledSolvedAnswerData D X V' growth kept
    ∃ (cls : ScheduledInitialClass data R) (r : ℝ) (positive : 0 < r),
      cls.SelectsWhen False (fun a => data.FullFloor a univ r positive) := by
  intro data
  obtain ⟨_, controls, cls, _, read, _⟩ :=
    selectedNativeFittedInitial_atControls (services := D) (Gx := Gx) (V₁ := V') (X₁ := X)
      (g' := growth) (kept := kept) (key := fun _ Q => max Q.jetOrder Q.taylorOrder) (bounded := true)
      measured R ∅ (by intro w h; exact (Finset.notMem_empty w h).elim)
      (fun _ => True) ∅ univ (by
        obtain ⟨need, level, powers, holds, atControls⟩ := build univ ⟨0, mem_univ _⟩
          (fun _ => closeDemands (fun i =>
            ((X.withOperandRoot true).atom (solvedLists (X.withOperandRoot true) kept) i).core) R)
        refine ⟨need, level, powers, holds, fun controls => ?_⟩
        obtain ⟨cap, order, paid⟩ := atControls controls
        exact ⟨cap, order, paid, fun _ _ _ _ => trivial⟩)
  refine ⟨cls, controls.sourcePrecision, controls.sourcePrecision_positive, fun Q same small => ?_⟩
  obtain ⟨a, W, on, common, advance, joins, cover, jet, taylor, shape, reserve, paid⟩ :=
    read Q same small
  exact ⟨a, W, on, common, advance, joins, cover, jet, taylor, shape, reserve, fun h => (paid h).1⟩

#print axioms ScheduledTrialBuilder.initial

end Builder

variable {C' : PacketCore choice.sheets.graph.Lift F n b} {V' : ServedChart C'}

set_option maxHeartbeats 5500000 in
theorem _root_.Hilbert16.CleanRoom.Route.SuccessorWindows.trialBuilder
    (W : SuccessorWindows choice) (weight0 : 0 ≤ weight)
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
    ∃ (growth : Fin v → PacketRequest m n k b → ℝ) (kept : KeptItems m v),
      (∀ e Q Q', Q.SameGrowthShape Q' → growth e Q = growth e Q') ∧
      (SymbolKeepsEntry (contextSymbols S) → kept.PreservesEntry k b) ∧
      ScheduledTrialBuilder (V := V.atPower t tlow (less.le.trans high)) (cut := cut)
        trial choice.sheets X V' growth kept := by
  intro tlow trial
  obtain ⟨ρ, _, positive, _, _, _, seams, margin⟩ := exists_solved_terminal_margin_with_seams choice.terminal
  have prepares := W.trialClasses weight0 H X equations ctx atlas slot marks powerFit below less positive seams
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
  obtain ⟨growth, kept, shape, entries, build⟩ :=
    exists_preparedCentralWorkingBuilder_ofReplies_by_class_above_withReserveBound
      (V := V.atPower t tlow (less.le.trans high)) (frameCut := cut) trial choice.sheets X V'
      (fun _ Q => max Q.jetOrder Q.taylorOrder) (H.short.atPower tlow less.le) ρ H.shape
      equations ctx atlas room context choice.mark marks background slot choice.reads firstMarks
      positive margin (bounded := true) True (fun _ _ _ => 0)
  refine ⟨growth, kept, shape, entries, fun part nonempty items => ?_⟩
  obtain ⟨need, level, powers, holds, atControls⟩ :=
    build part nonempty (fun _ _ => 0) (fun _ _ _ _ => le_rfl) items
  exact ⟨need, level, powers, holds, fun controls => atControls (some controls) (prepares (some controls))⟩

#print axioms SuccessorWindows.trialBuilder

end Hilbert16.CleanRoom.Series
