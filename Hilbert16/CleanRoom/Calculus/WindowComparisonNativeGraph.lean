import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowPathServingFrameClasses
/-! # A comparison graph for the selected bounded-window families
Source: `04-calculus.tex:36–77,223–241,662–694,795–1004,1068–1087`.
-/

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

end Hilbert16.CleanRoom
