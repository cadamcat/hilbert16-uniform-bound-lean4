import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.PreparedSquareSelectedSolve
import Hilbert16.CleanRoom.Calculus.ScheduledFullComparison
/-! # The common chart of a selected regular successor

Select a single graph and its wide chart before evaluating later
formulas. Every further restriction of the side power keeps the
same marks, identifying order, and graph. The neighbourhoods and
ceilings of the window service can depend on the finite order.
Source: `04-calculus.tex:197–241,663–694,795–939,1068–1087`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {old : ServedChart S.context} {weight : ℝ}

structure SuccessorWindows (choice : PreparedSquareSheetSelection (S := S) old weight) where
  previous : ChartWindowService old
  native : ∀ words, NativeWindowEquationSelections S old.toWideChart choice.sheets.old
    choice.sheets.power words
  wide : ServedChart choice.sheets.wideChartCore
  chart : wide.chart = choice.sheets.wideChartCore
  marks : wide.mark = fun φ sign j => pathMark choice.sheets.old S.context.firstBand φ sign j
  order : wide.order = 7
  power : wide.power = 2 + (min 4 choice.sheets.outer - 2) / 3
  windows : ChartWindowService wide
  near : ℕ → Set (ComplexSpace n)
  service : PreparedRoomServices wide near

theorem successorWindows_of_selection (choice : PreparedSquareSheetSelection (S := S) old weight)
    (weight0 : 0 ≤ weight) (previous : ChartWindowService old)
    (native : ∀ words, NativeWindowEquationSelections S old.toWideChart choice.sheets.old
      choice.sheets.power words) : Nonempty (SuccessorWindows choice) := by
  obtain ⟨depth, useFrame⟩ := previous.nativeFrameClasses (S := S)
  have frame : NativeWindowFrameClasses old.toWideChart choice.sheets.old choice.sheets.order
      choice.sheets.power depth := by
    rw [choice.mark, choice.power]
    exact useFrame.raiseTrialOrder choice.order
  obtain ⟨wide, chart, marks, level, power⟩ :=
    ReserveDraft.preparedWideServedChart_of_nativeReplies choice.sheets weight0 frame native (fun t => by
      obtain ⟨U, area, jets⟩ := previous.1 t
      exact ⟨U, area.opened, area.contains, jets⟩)
  obtain ⟨_, windows, near, service⟩ := choice.sheets.scheduledSolvedWindows previous choice.mark choice.order
    choice.power weight0 native wide chart marks level power.le
  exact ⟨⟨previous, native, wide, chart, marks, level, power, windows, near, service⟩⟩

theorem SuccessorWindows.forPower {choice : PreparedSquareSheetSelection (S := S) old weight}
    (W : SuccessorWindows choice) {p : ℝ} (low : 2 < p) (high : p ≤ W.wide.power) :
    ChartWindowService (W.wide.atPower p low high) ∧
      ∃ U, PreparedRoomServices (W.wide.atPower p low high) U := by
  have service := W.windows.atPower low high
  exact ⟨service, service.preparedRooms⟩

variable {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {service : ScheduledPreparedEvaluationService Y B}

end Hilbert16.CleanRoom.Route
