import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.RoomServing
import Hilbert16.CleanRoom.Calculus.SelectedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedWindowBoundedOrders
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomCompatibility
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # One solved room for fitted requests of bounded orders -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.SheetGraph

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The wide solved chart serves the frame trials of every fitted request
within the prescribed finite order bound, using one ordinary
neighbourhood and one angle ceiling. Its identifying backgrounds have
bounded jets through order seven on that neighbourhood.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,223–241,663–694,795–869,927–1004`. -/
theorem wideChartCore_servesThroughOrders (G : SheetGraph X L weight)
    {basePower : ℝ} (baseGt : 2 < basePower) (baseLe : basePower ≤ 2 + (min 4 G.outer - 2) / 3)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W G.old G.order G.power depth)
    (native : ∀ words, NativeWindowEquationSelections S W G.old G.power words)
    (old : ∀ J, ∃ near : Set (ComplexSpace (n + q)), IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
      WindowBackgroundsIn W.chart near J) (bound : ℕ) :
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)), (∀ j, 0 < cap j) ∧ RealNeighbourhood G.wideChartCore near ∧
      SlowBackgroundsIn G.wideChartCore near 7 ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) → ∃ jets : ℕ,
          ServesRoomsWith G.wideChartCore (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7
            basePower near (G.firstRayDepth G.wideChartCore) jets Q := by
  obtain ⟨cap, near, positive, room, backgrounds, serve⟩ :=
    G.wideChartCore_windowServesThroughOrders baseGt baseLe weight0 frame native old bound
  refine ⟨cap, near, positive, room, backgrounds.slowBackgroundsIn, fun Q hj ht angles => ?_⟩
  obtain ⟨jets, paid⟩ := serve Q hj ht angles
  exact ⟨jets, paid.servesRoomsWith⟩

#print axioms wideChartCore_servesThroughOrders

end Hilbert16.CleanRoom.SheetGraph
