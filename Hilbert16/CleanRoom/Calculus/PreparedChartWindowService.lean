import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CanonicalFlagSeed
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.RoomServing
import Hilbert16.CleanRoom.Calculus.RoomSlotWindowBackgrounds
import Hilbert16.CleanRoom.Calculus.RootWindowOrderBound
import Hilbert16.CleanRoom.Calculus.SelectedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedSlotCharts
import Hilbert16.CleanRoom.Calculus.SolvedWindowBoundedOrders
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RootBasis
/-! # Window service on a selected chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The selected chart provides windows below its side power, with a
room and cap at each finite bound. Its real background jets are read at
the requested order. Source: `04-calculus.tex:34–77,199–241,795–869`. -/
def ChartWindowService (V : ServedChart C) : Prop :=
  (∀ J, ∃ U : Set (ComplexSpace n), RealNeighbourhood V.chart U ∧ WindowBackgroundsIn V.chart U J) ∧
  ∃ (ray : RayDepth V.chart) (cap : ℕ → Fin m → ℝ), (∀ B j, 0 < cap B j) ∧
    ∀ B : ℕ, ∃ (near : Set (ComplexSpace n)) (jets : ℕ),
      RealNeighbourhood V.chart near ∧
      ∀ p : ℝ, 2 < p → p ≤ V.power → ∀ Q : PacketRequest m n k b,
        Q.jetOrder ≤ B → Q.taylorOrder ≤ B → (∀ j, Q.maximumJoinEpsilon j ≤ cap B j) →
        WindowServesRoomsWith V.chart V.mark V.order p near ray jets Q

/-- Restricting the packet does not change the chart on which the windows
and backgrounds are read. Source: `04-calculus.tex:223–241,623–652`. -/
theorem ChartWindowService.restrict {V : ServedChart C} (service : ChartWindowService V)
    {D : PacketCore Tag F n b} (cut : PacketRestriction C D) : ChartWindowService (V.restrict cut) :=
  service

/-- The central solved members inherit the windows of the chart on their
common real frame. Source: `04-calculus.tex:90–127,223–241,905–1004`. -/
theorem ChartWindowService.ofFrame {V : ServedChart C} (service : ChartWindowService V)
    {D : PacketCore Tag F n b} (background : D.background = C.background)
    (logarithm : D.logarithm = C.logarithm) (inside : D.realDomain ⊆ C.realDomain)
    (lift : ∀ x ∈ D.realDomain, D.realLift x = C.realLift x) :
    ChartWindowService (Series.ServedChart.ofFrame V background logarithm inside lift) :=
  service

/-- The same windows serve at powers allowed by the restricted chart.
Source: `04-calculus.tex:34–77,223–241,795–869`. -/
theorem ChartWindowService.atPower {V : ServedChart C} (service : ChartWindowService V)
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power) : ChartWindowService (V.atPower p low high) := by
  obtain ⟨backgrounds, ray, cap, positive, atBound⟩ := service
  refine ⟨backgrounds, ray, cap, positive, fun B => ?_⟩
  obtain ⟨near, jets, room, read⟩ := atBound B
  exact ⟨near, jets, room, fun r r0 rle => read r r0 (rle.trans high)⟩

/-- Each request takes the frame room and ceiling for its own finite order
bound. Source: `04-calculus.tex:34–77,199–241,795–869`. -/
theorem ChartWindowService.nativeFrameClasses {q : ℕ} {u : Space q}
    {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
    {V : ServedChart S.context} (service : ChartWindowService V) :
    ∃ ray : RayDepth V.chart, NativeWindowFrameClasses V.toWideChart V.mark V.order V.power ray := by
  obtain ⟨ray, cap, positive, atBound⟩ := service.2
  refine ⟨ray, nativeWindowFrameClasses_of_boundedOrderService cap positive fun B => ?_⟩
  obtain ⟨near, jets, room, read⟩ := atBound B
  exact ⟨near, jets, room.opened, room.contains, read V.power V.room le_rfl⟩

variable {Tag₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {K₀ : PacketCore Tag₀ F n₀ b₀}

/-- The primitive root supplies the window service on its marked chart. -/
theorem _root_.Hilbert16.CleanRoom.RootFrame.chartWindowService
    {coords : RealFlagCoordinates F n b} {K : PacketCore (FlagLift F) F n b} {V : ServedChart K}
    (root : RootFrame coords V.chart) (marks : V.mark = RootFrame.rootMark F)
    (identifies : V.order = 7) (powerFit : V.power ≤ 4) (anchors : PacketRegimeWitness K₀) :
    ChartWindowService V := by
  obtain ⟨near, ray, room, backgrounds, windows⟩ := root.windowServicesAndBackgrounds_upToOrders anchors
  refine ⟨fun J => ⟨near, room, backgrounds J⟩, ray, fun _ _ => 1, fun _ _ => one_pos, fun B => ?_⟩
  refine ⟨near, 9 + B + B, room, fun p low high Q jet taylor _ => ?_⟩
  rw [marks, identifies]
  exact windows p low.le (high.trans powerFit) B Q jet taylor

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom.SheetGraph

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth

variable {Tag Tag₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k}
  {b : Space n} {b₀ : Space n₀} {u : Space q} {K₀ : PacketCore Tag₀ F n₀ b₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The selected solved slot retains its window service and background
jets on the output chart with the actual retained marks.
Source: `04-calculus.tex:42–77,663–694,795–869,943–967`. -/
theorem chartWindowService_on_solvedChart (G : SheetGraph X L weight)
    {Z : PacketCore G.graph.Lift F n b} (V : ServedChart Z)
    (chart : V.chart = G.wideChartCore)
    (marks : V.mark = fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
    (identifies : V.order = 7) (powerFit : V.power ≤ 2 + (min 4 G.outer - 2) / 3)
    (anchors : PacketRegimeWitness K₀) (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W G.old G.order G.power depth)
    (native : ∀ words, NativeWindowEquationSelections S W G.old G.power words)
    (old : ∀ J, ∃ U : Set (ComplexSpace (n + q)), RealNeighbourhood W.chart U ∧
      WindowBackgroundsIn W.chart U J) :
    ChartWindowService V := by
  classical
  have oldBounds J : ∃ U : Set (ComplexSpace (n + q)), IsOpen U ∧ Blueprint.complexify (Fin.append b u) ∈ U ∧
      WindowBackgroundsIn W.chart U J := by
    obtain ⟨U, room, bound⟩ := old J
    exact ⟨U, room.opened, room.contains, bound⟩
  choose cap near jets positive room _backgrounds read using
    G.wideChartCore_windowServesThroughOrders_atUniformJets_forPowers weight0 frame native oldBounds
  refine ⟨?_, ?_⟩
  · intro J
    obtain ⟨U, room, bound⟩ := old J
    rw [chart]
    exact G.wideChartCore_windowBackgrounds anchors room J bound
  · rw [chart, marks, identifies]
    exact ⟨G.firstRayDepth G.wideChartCore, cap, positive, fun B =>
      ⟨near B, jets B, room B, fun p low high => read B p low (high.trans powerFit)⟩⟩

end Hilbert16.CleanRoom.SheetGraph

#print axioms Hilbert16.CleanRoom.JointGrowth.ChartWindowService.restrict
#print axioms Hilbert16.CleanRoom.JointGrowth.ChartWindowService.ofFrame
#print axioms Hilbert16.CleanRoom.JointGrowth.ChartWindowService.atPower
#print axioms Hilbert16.CleanRoom.JointGrowth.ChartWindowService.nativeFrameClasses
#print axioms Hilbert16.CleanRoom.RootFrame.chartWindowService
#print axioms Hilbert16.CleanRoom.SheetGraph.chartWindowService_on_solvedChart
