import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.PulledCore
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomServing
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.SelectedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.SolvedWindowByOrder
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowBoundedOrders
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # A solved ordinary room before bounded orders are requested

The finitely many possible Taylor orders share a room and a positive
angle ceiling. The request keeps its own lead and cut.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,223–241,663–694,795–869,927–1004`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SheetGraph

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- Up to a finite bound on the jet and Taylor orders, the selected
solved slot serves its requests on one ordinary neighbourhood. -/
theorem roomChart_windowServesThroughOrders (G : SheetGraph X L weight)
    (σ : G.SheetRoom) {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z)
    (bgCover : ∀ sign j l, LocalLiftedInclusion (solvedBackgrounds G sign j l) (Z.background sign j l))
    (logCover : ∀ sign j l, LocalLiftedInclusion (solvedLogarithms G sign j l) (Z.logarithm sign j l))
    {basePower : ℝ} (baseGt : 2 < basePower) (baseLe : basePower ≤ 2 + (min 4 G.outer - 2) / 3)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W G.old G.order G.power depth)
    (native : ∀ words, NativeWindowEquationSelections S W G.old G.power words)
    (old : ∀ J, ∃ near : Set (ComplexSpace (n + q)), IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
      WindowBackgroundsIn W.chart near J) (bound : ℕ) :
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)), (∀ j, 0 < cap j) ∧ RealNeighbourhood Z near ∧
      WindowBackgroundsIn Z near 7 ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) → ∃ jets : ℕ,
          WindowServesRoomsWith Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7
            basePower near (G.firstRayDepth Z) jets Q := by
  exact exists_windowServesThroughOrders fun order =>
    G.roomChart_windowServesAtOrders σ slot bgCover logCover baseGt baseLe weight0 frame native old bound order

/-- The selected wide solved chart serves bounded requests in the common
ordinary room. -/
theorem wideChartCore_windowServesThroughOrders (G : SheetGraph X L weight)
    {basePower : ℝ} (baseGt : 2 < basePower) (baseLe : basePower ≤ 2 + (min 4 G.outer - 2) / 3)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W G.old G.order G.power depth)
    (native : ∀ words, NativeWindowEquationSelections S W G.old G.power words)
    (old : ∀ J, ∃ near : Set (ComplexSpace (n + q)), IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
      WindowBackgroundsIn W.chart near J) (bound : ℕ) :
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)), (∀ j, 0 < cap j) ∧ RealNeighbourhood G.wideChartCore near ∧
      WindowBackgroundsIn G.wideChartCore near 7 ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) → ∃ jets : ℕ,
          WindowServesRoomsWith G.wideChartCore (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7
            basePower near (G.firstRayDepth G.wideChartCore) jets Q := by
  have bg (sign : Bool) (j l : Fin m) :
      LocalLiftedInclusion (solvedBackgrounds G sign j l) (G.wideChartCore.background sign j l) := by
    unfold solvedBackgrounds
    exact Stage.LocalLiftedInclusion.self _
  have logs (sign : Bool) (j l : Fin m) :
      LocalLiftedInclusion (solvedLogarithms G sign j l) (G.wideChartCore.logarithm sign j l) := by
    unfold solvedLogarithms
    exact Stage.LocalLiftedInclusion.self _
  exact G.roomChart_windowServesThroughOrders G.wideSheetRoom G.wideChartCore_roomSlot bg logs
    baseGt baseLe weight0 frame native old bound

/-- Up to a finite bound on the jet and Taylor orders, the selected
solved slot serves its requests on one ordinary neighbourhood at
one trial reading order. -/
theorem roomChart_windowServesThroughOrders_atUniformJets_forPowers (G : SheetGraph X L weight)
    (σ : G.SheetRoom) {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z)
    (bgCover : ∀ sign j l, LocalLiftedInclusion (solvedBackgrounds G sign j l) (Z.background sign j l))
    (logCover : ∀ sign j l, LocalLiftedInclusion (solvedLogarithms G sign j l) (Z.logarithm sign j l))
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W G.old G.order G.power depth)
    (native : ∀ words, NativeWindowEquationSelections S W G.old G.power words)
    (old : ∀ J, ∃ near : Set (ComplexSpace (n + q)), IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
      WindowBackgroundsIn W.chart near J) (bound : ℕ) :
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)) (jets : ℕ), (∀ j, 0 < cap j) ∧ RealNeighbourhood Z near ∧
      WindowBackgroundsIn Z near 7 ∧
      ∀ basePower : ℝ, 2 < basePower → basePower ≤ 2 + (min 4 G.outer - 2) / 3 →
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
          WindowServesRoomsWith Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7
            basePower near (G.firstRayDepth Z) jets Q := by
  obtain ⟨cap, near, jets, positive, room, backgrounds, serve⟩ :=
    exists_windowServesThroughOrders_forPowers
      (admitted := fun p => 2 < p ∧ p ≤ 2 + (min 4 G.outer - 2) / 3) (jetOrder := bound)
      (bound := bound) (depth := G.firstRayDepth Z) fun order => by
        obtain ⟨cap, near, jets, positive, room, backgrounds, serve⟩ :=
          G.roomChart_windowServesAtOrders_atUniformJets_forPowers σ slot bgCover logCover
            weight0 frame native old bound order
        exact ⟨cap, near, jets, positive, room, backgrounds, fun p hp => serve p hp.1 hp.2⟩
  exact ⟨cap, near, jets, positive, room, backgrounds, fun p low high => serve p ⟨low, high⟩⟩

/-- The selected wide solved chart serves bounded requests in the common
ordinary room at one trial reading order. -/
theorem wideChartCore_windowServesThroughOrders_atUniformJets_forPowers (G : SheetGraph X L weight)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W G.old G.order G.power depth)
    (native : ∀ words, NativeWindowEquationSelections S W G.old G.power words)
    (old : ∀ J, ∃ near : Set (ComplexSpace (n + q)), IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
      WindowBackgroundsIn W.chart near J) (bound : ℕ) :
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)) (jets : ℕ), (∀ j, 0 < cap j) ∧ RealNeighbourhood G.wideChartCore near ∧
      WindowBackgroundsIn G.wideChartCore near 7 ∧
      ∀ basePower : ℝ, 2 < basePower → basePower ≤ 2 + (min 4 G.outer - 2) / 3 →
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
          WindowServesRoomsWith G.wideChartCore (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7
            basePower near (G.firstRayDepth G.wideChartCore) jets Q := by
  have bg (sign : Bool) (j l : Fin m) :
      LocalLiftedInclusion (solvedBackgrounds G sign j l) (G.wideChartCore.background sign j l) := by
    unfold solvedBackgrounds
    exact Stage.LocalLiftedInclusion.self _
  have logs (sign : Bool) (j l : Fin m) :
      LocalLiftedInclusion (solvedLogarithms G sign j l) (G.wideChartCore.logarithm sign j l) := by
    unfold solvedLogarithms
    exact Stage.LocalLiftedInclusion.self _
  exact G.roomChart_windowServesThroughOrders_atUniformJets_forPowers G.wideSheetRoom G.wideChartCore_roomSlot bg logs
    weight0 frame native old bound

/-- Up to a finite bound on the jet and Taylor orders, the selected
solved slot serves its requests on one ordinary neighbourhood at
one trial reading order. -/
theorem roomChart_windowServesThroughOrders_atUniformJets (G : SheetGraph X L weight)
    (σ : G.SheetRoom) {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z)
    (bgCover : ∀ sign j l, LocalLiftedInclusion (solvedBackgrounds G sign j l) (Z.background sign j l))
    (logCover : ∀ sign j l, LocalLiftedInclusion (solvedLogarithms G sign j l) (Z.logarithm sign j l))
    {basePower : ℝ} (baseGt : 2 < basePower) (baseLe : basePower ≤ 2 + (min 4 G.outer - 2) / 3)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W G.old G.order G.power depth)
    (native : ∀ words, NativeWindowEquationSelections S W G.old G.power words)
    (old : ∀ J, ∃ near : Set (ComplexSpace (n + q)), IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
      WindowBackgroundsIn W.chart near J) (bound : ℕ) :
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)) (jets : ℕ), (∀ j, 0 < cap j) ∧ RealNeighbourhood Z near ∧
      WindowBackgroundsIn Z near 7 ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
          WindowServesRoomsWith Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7
            basePower near (G.firstRayDepth Z) jets Q := by
  obtain ⟨cap, near, jets, positive, room, backgrounds, serve⟩ :=
    G.roomChart_windowServesThroughOrders_atUniformJets_forPowers σ slot bgCover logCover
      weight0 frame native old bound
  exact ⟨cap, near, jets, positive, room, backgrounds, serve basePower baseGt baseLe⟩

/-- The selected wide solved chart serves bounded requests in the common
ordinary room at one trial reading order. -/
theorem wideChartCore_windowServesThroughOrders_atUniformJets (G : SheetGraph X L weight)
    {basePower : ℝ} (baseGt : 2 < basePower) (baseLe : basePower ≤ 2 + (min 4 G.outer - 2) / 3)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W G.old G.order G.power depth)
    (native : ∀ words, NativeWindowEquationSelections S W G.old G.power words)
    (old : ∀ J, ∃ near : Set (ComplexSpace (n + q)), IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
      WindowBackgroundsIn W.chart near J) (bound : ℕ) :
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)) (jets : ℕ), (∀ j, 0 < cap j) ∧ RealNeighbourhood G.wideChartCore near ∧
      WindowBackgroundsIn G.wideChartCore near 7 ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
          WindowServesRoomsWith G.wideChartCore (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7
            basePower near (G.firstRayDepth G.wideChartCore) jets Q := by
  obtain ⟨cap, near, jets, positive, room, backgrounds, serve⟩ :=
    G.wideChartCore_windowServesThroughOrders_atUniformJets_forPowers weight0 frame native old bound
  exact ⟨cap, near, jets, positive, room, backgrounds, serve basePower baseGt baseLe⟩

theorem roomChart_windowServesThroughOrders_withUniformJets (G : SheetGraph X L weight)
    (σ : G.SheetRoom) {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z)
    (bgCover : ∀ sign j l, LocalLiftedInclusion (solvedBackgrounds G sign j l) (Z.background sign j l))
    (logCover : ∀ sign j l, LocalLiftedInclusion (solvedLogarithms G sign j l) (Z.logarithm sign j l))
    {basePower : ℝ} (baseGt : 2 < basePower) (baseLe : basePower ≤ 2 + (min 4 G.outer - 2) / 3)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W G.old G.order G.power depth)
    (native : ∀ words, NativeWindowEquationSelections S W G.old G.power words)
    (old : ∀ J, ∃ near : Set (ComplexSpace (n + q)), IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
      WindowBackgroundsIn W.chart near J) (bound : ℕ) :
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)) (jets : ℕ), (∀ j, 0 < cap j) ∧ RealNeighbourhood Z near ∧
      WindowBackgroundsIn Z near 7 ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
          WindowServesRoomsWith Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7
            basePower near (G.firstRayDepth Z) jets Q := by
  exact G.roomChart_windowServesThroughOrders_atUniformJets σ slot bgCover logCover baseGt baseLe
    weight0 frame native old bound

theorem wideChartCore_windowServesThroughOrders_withUniformJets (G : SheetGraph X L weight)
    {basePower : ℝ} (baseGt : 2 < basePower) (baseLe : basePower ≤ 2 + (min 4 G.outer - 2) / 3)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W G.old G.order G.power depth)
    (native : ∀ words, NativeWindowEquationSelections S W G.old G.power words)
    (old : ∀ J, ∃ near : Set (ComplexSpace (n + q)), IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
      WindowBackgroundsIn W.chart near J) (bound : ℕ) :
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)) (jets : ℕ), (∀ j, 0 < cap j) ∧ RealNeighbourhood G.wideChartCore near ∧
      WindowBackgroundsIn G.wideChartCore near 7 ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
          WindowServesRoomsWith G.wideChartCore (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7
            basePower near (G.firstRayDepth G.wideChartCore) jets Q := by
  exact G.wideChartCore_windowServesThroughOrders_atUniformJets baseGt baseLe weight0 frame native old bound

#print axioms roomChart_windowServesThroughOrders_withUniformJets
#print axioms wideChartCore_windowServesThroughOrders_withUniformJets
#print axioms roomChart_windowServesThroughOrders_atUniformJets_forPowers
#print axioms wideChartCore_windowServesThroughOrders_atUniformJets_forPowers
#print axioms roomChart_windowServesThroughOrders_atUniformJets
#print axioms wideChartCore_windowServesThroughOrders_atUniformJets
#print axioms roomChart_windowServesThroughOrders
#print axioms wideChartCore_windowServesThroughOrders

end Hilbert16.CleanRoom.SheetGraph
