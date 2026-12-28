import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.RecordedPathComparison
import Hilbert16.CleanRoom.Calculus.SelectedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowPathServingFrameClasses
import Hilbert16.CleanRoom.Calculus.WindowPreparedComparison
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # A comparison graph for the selected bounded-window families
Source: `04-calculus.tex:36–77,223–241,662–694,795–1004,1068–1087`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R.problem}

/-- A comparison graph with its identifying orders and path marks fixed
before all the finite requests of its bounded-window promise. -/
def WindowComparisonGraph (graph : LiftedImplicitGraph S R branch) : Prop :=
  ∃ (previous broad identify : ℕ) (marking : ComparisonMarking F b graph.Lift),
    WindowComparisonGraphMarked graph previous broad identify marking

variable {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The selected frame representatives and scalar replies supply the recorded
comparison at the orders determined by the old coherences. -/
theorem SheetGraph.windowComparisonGraph_of_nativeFrameClasses (G : SheetGraph X L weight)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W G.old G.order G.power depth)
    (native : ∀ words, NativeWindowEquationSelections S W G.old G.power words) :
    WindowComparisonGraph G.graph := by
  let previous := S.contextData.coherenceOrder + ∑ c, (P.data c).coherenceOrder
  let broad := max (G.order + 3) (previous + 3)
  have context : S.contextData.coherenceOrder ≤ previous := by
    dsimp [previous]
    omega
  have data (c : Fin q) : (P.data c).coherenceOrder ≤ previous := by
    have single : (P.data c).coherenceOrder ≤ ∑ j, (P.data j).coherenceOrder :=
      Finset.single_le_sum (fun j _ => Nat.zero_le ((P.data j).coherenceOrder)) (Finset.mem_univ c)
    dsimp [previous]
    omega
  have margin : previous + 2 < broad :=
    (Nat.lt_succ_self (previous + 2)).trans_le (le_max_right _ _)
  have serving : WindowPathServed G.graph broad broad G.comparisonMarking :=
    G.windowPathServed_of_nativeFrameClasses (le_max_left _ _) le_rfl weight0 frame native
  exact ⟨previous, broad, broad, G.comparisonMarking,
    G.windowComparisonGraphMarked_of_serving context data margin le_rfl serving⟩

/-- The actual old coherence orders determine the comparison orders
before the selected native schedules serve the finite demands. -/
theorem SheetGraph.windowComparisonGraph_of_nativeSelections (G : SheetGraph X L weight)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frameCap : Fin m → ℝ) (frameCap0 : ∀ j, 0 < frameCap j)
    (frame : ∀ R : PacketRequest m (n + q) k (Fin.append b u), (∀ j, R.maximumJoinEpsilon j ≤ frameCap j) →
      ∃ (near : Set (ComplexSpace (n + q))) (jets : ℕ), IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
        WindowServesRoomsWith W.chart G.old G.order G.power near depth jets R)
    (native : ∀ words, NativeWindowEquationSelections S W G.old G.power words) :
    WindowComparisonGraph G.graph :=
  G.windowComparisonGraph_of_nativeFrameClasses weight0
    (nativeWindowFrameClasses_of_commonCeiling frameCap frameCap0 frame) native

#print axioms SheetGraph.windowComparisonGraph_of_nativeFrameClasses
#print axioms SheetGraph.windowComparisonGraph_of_nativeSelections

end Hilbert16.CleanRoom
