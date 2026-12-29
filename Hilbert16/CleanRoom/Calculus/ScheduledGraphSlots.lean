import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Calculus.IndexedCutGeometry
import Hilbert16.CleanRoom.Calculus.PreparedSquareSelectedSolve
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedEvaluation
import Hilbert16.CleanRoom.Calculus.ScheduledTrialCut
/-! # The recorded slots of the same regular graph

The stored slots keep the calculated arrays, backgrounds and the
cofinal projected clock. Each evaluated list uses its own cut of
that graph. Its real reading only needs the original common frame
and the actual pulled slots.
Source: `04-calculus.tex:197–241,663–694,927–953,1068–1105`. -/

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

theorem RecordedGraphSlots.library {w : ℕ}
    {raw : Fin (d + 1 + w) → RealPacketField Tag F (n + q) (Fin.append b u)}
    (slots : RecordedGraphSlots choice raw) : ScheduledPreparedRawLibrary choice.sheets.graph raw := by
  obtain ⟨Z, record, shared, pulled, _, _, wide, _⟩ := slots
  exact ⟨Z, record, shared, pulled, wide⟩

end Hilbert16.CleanRoom.Route
