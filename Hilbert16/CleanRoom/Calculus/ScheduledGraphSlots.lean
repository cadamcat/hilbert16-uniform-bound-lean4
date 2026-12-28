import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.CalculatedArrays
import Hilbert16.CleanRoom.Calculus.IndexedCutGeometry
import Hilbert16.CleanRoom.Calculus.PreparedSquareSelectedSolve
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedEvaluation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.ScheduledTrialCut
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedMembersOfGraph
import Hilbert16.CleanRoom.Calculus.SolvedRegime
import Hilbert16.CleanRoom.Calculus.SolvedRestricted
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphAssembly
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
import Hilbert16.LocalElimination.TestLaws
/-! # The recorded slots of the same regular graph

The stored slots keep the calculated arrays, backgrounds and the
cofinal projected clock. Each evaluated list uses its own cut of
that graph. Its real reading only needs the original common frame
and the actual pulled slots.
Source: `04-calculus.tex:197–241,663–694,927–953,1068–1105`. -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.CleanRoom.Series Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.PacketFormula

variable {Tag : Type} {m n k q v d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {weight : ℝ} {choice : PreparedSquareSheetSelection (S := S) V weight}

/-- The slots in the order of the input list, with the original
projection of the graph and its leading coefficient identities. -/
def RecordedGraphSlots [NeZero v] (choice : PreparedSquareSheetSelection (S := S) V weight)
    (raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)) : Prop :=
  ∃ Z : Fin v → PacketCore choice.sheets.graph.Lift F n b,
    ScheduledPreparedRecorded (Z 0) Z ∧ SharedFrame Z ∧
    (∀ i, PulledSlot choice.sheets.graph (raw i) (Z i)) ∧
    (∀ i, CalculatedScalar choice.sheets.graph (raw i) (Z i)) ∧
    CalculatedBackgrounds choice.sheets.graph (Z 0) ∧ WideFrame (Z 0) ∧ RoomCofinal S.context (Z 0)

theorem RecordedGraphSlots.of_cut [NeZero v]
    {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
    (cut : PacketRestriction S.context (raw 0).core)
    (frame : ∀ i, FrameOf (raw 0).core (raw i).core)
    (contains : ∀ i, (raw 0).core.realDomain ⊆ (raw i).core.realDomain)
    (clean : Fin v → Bool) (positive : ∀ i, clean i = true → (raw i).core.tree.array.IsPositive)
    (tag : choice.sheets.graph.Lift) (direction : Fin (n + k)) (lists : Fin v → ItemDomainLists m n b)
    (served : ServedChart choice.sheets.wideChartCore)
    (record : let X := frameCutMembers_of_occurrences choice.sheets cut frame contains clean positive tag direction
      let Z := fun e => ((X.withOperandRoot true).atom lists e).core
      ScheduledPreparedRecorded (Z 0) Z) :
    RecordedGraphSlots choice raw := by
  obtain ⟨shared, slots, arrays, backgrounds, tail⟩ :=
    frameCutCentralSlots_of_occurrences choice.sheets cut frame contains clean positive tag direction lists
  let chart := frameCutServedChartOfWide_of_occurrences choice.sheets cut frame contains clean positive tag direction lists served
  exact ⟨_, record, shared, slots, arrays, backgrounds, ⟨chart.toWideChart⟩, tail⟩

theorem RecordedGraphSlots.library {w : ℕ}
    {raw : Fin (d + 1 + w) → RealPacketField Tag F (n + q) (Fin.append b u)}
    (slots : RecordedGraphSlots choice raw) : ScheduledPreparedRawLibrary choice.sheets.graph raw := by
  obtain ⟨Z, record, shared, pulled, _, _, wide, _⟩ := slots
  exact ⟨Z, record, shared, pulled, wide⟩

theorem RecordedGraphSlots.step
    {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
    {A : PacketRegimeWitness (Y 0).core}
    (service : ScheduledPreparedEvaluationService Y A)
    (positive : ∀ i, (Y i).Positive) (context : S.context = (Y 0).core)
    (stored : RecordedGraphSlots choice Y)
    (lists : ∀ w (fs : Fin w → PacketFormula (d + 1) (n + q) m k)
      (valid : ∀ i, Stage.wellFormed Y A (fs i)),
      RecordedGraphSlots choice (service.evaluate w fs valid).evaluation.fields) :
    ∃ step : ScheduledPreparedRegularStep S Y A,
      ∀ w (fs : Fin w → PacketFormula (d + 1) (n + q) m k)
        (valid : ∀ i, Stage.wellFormed Y A (fs i)),
        ScheduledPreparedRawLibrary step.graph (service.evaluate w fs valid).evaluation.fields := by
  obtain ⟨Z, record, frame, pulled, arrays, backgrounds, wide, tail⟩ := stored
  have cofinal : RoomCofinal (Y 0).core (Z 0) := context ▸ tail
  let common := common_of_graphSlots positive record.complex frame pulled
  have ready := solverReady_fields _ common
  obtain ⟨clock, strict, along⟩ := regimeAt_erased A (Z 0) (cofinal A)
  exact ⟨⟨_, _, choice.sheets.graph, Z, common,
    ⟨record, ready.2.1 0, ready.2.2.1, ready.2.2.2⟩, pulled,
    cofinal, clock, strict, along⟩, fun w fs valid => (lists w fs valid).library⟩

#print axioms RecordedGraphSlots.of_cut
#print axioms RecordedGraphSlots.library
#print axioms RecordedGraphSlots.step

end Hilbert16.CleanRoom.Route
