import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedEvaluation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.SelectedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowComparisonNativeGraph
import Hilbert16.CleanRoom.Calculus.WindowRoomCompatibility
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServiceTrialOrder
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The common geometric service at a regular successor

Only the old equation occurrences and the finite geometric order
enter the two comparison schedules. The same selections supply the
new chart windows and their ordinary restrictions.
Source: `04-calculus.tex:34–77,662–694,795–869,927–939,1077–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth
open JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {C : PacketCore Tag F n b} {V : ServedChart C}

/-- At each finite order take the intersection of the ray room and
the real background room. The same jets work throughout the class. -/
theorem JointGrowth.ChartWindowService.preparedRooms (windows : ChartWindowService V) :
    ∃ near, LaterWordsDraft.PreparedRoomServices V near := by
  obtain ⟨U, area, bg⟩ := windows.1 V.order
  obtain ⟨ray, cap, pos, through⟩ := windows.2
  choose room jets real serves using through
  refine ⟨fun B => U ∩ room B, fun B => ⟨cap B, ray, pos B,
    ⟨area.opened.inter (real B).opened, ⟨area.contains, (real B).contains⟩, fun x hx => area.real x hx.1⟩,
    bg.slowBackgroundsIn.mono inter_subset_left, fun Q jet taylor angles => ?_⟩⟩
  exact ⟨jets B, (serves B V.power V.room le_rfl Q jet taylor angles).servesRoomsWith.mono inter_subset_right⟩

variable {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {old : ServedChart S.context} {X : WideSquare S old.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The chosen old frame gives the comparison graph and the geometric
room services of the new slot. The schedule for a given word order
uses only the selected equation data of that order. -/
theorem SheetGraph.scheduledSolvedWindows (G : SheetGraph X L weight)
    (previous : ChartWindowService old) (mark : G.old = old.mark) (order : old.order ≤ G.order)
    (power : G.power = old.power) (weight0 : 0 ≤ weight)
    (native : ∀ words, NativeWindowEquationSelections S old.toWideChart G.old G.power words)
    {Z : PacketCore G.graph.Lift F n b} (slot : ServedChart Z)
    (chart : slot.chart = G.wideChartCore)
    (marks : slot.mark = fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
    (identifies : slot.order = 7) (powerFit : slot.power ≤ 2 + (min 4 G.outer - 2) / 3) :
    WindowComparisonGraph G.graph ∧ ChartWindowService slot ∧
      ∃ near, LaterWordsDraft.PreparedRoomServices slot near := by
  obtain ⟨depth, useFrame⟩ := previous.nativeFrameClasses (S := S)
  have frame : NativeWindowFrameClasses old.toWideChart G.old G.order G.power depth := by
    rw [mark, power]
    exact useFrame.raiseTrialOrder order
  have windows := G.chartWindowService_on_solvedChart slot chart marks identifies powerFit
    S.contextData.regime weight0 frame native previous.1
  exact ⟨G.windowComparisonGraph_of_nativeFrameClasses weight0 frame native, windows, windows.preparedRooms⟩

#print axioms JointGrowth.ChartWindowService.preparedRooms
#print axioms SheetGraph.scheduledSolvedWindows

end Hilbert16.CleanRoom
