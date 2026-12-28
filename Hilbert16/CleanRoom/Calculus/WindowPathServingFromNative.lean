import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.RecordedPathComparison
import Hilbert16.CleanRoom.Calculus.SelectedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowPreparedComparison
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The recorded comparison from the native finite equation schedules
Source: `03-separation.tex:91–147,191–205`; `04-calculus.tex:34–77,795–1004`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SheetGraph

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The two comparison word sets are scheduled using the actual selected
scalar classes and the window service of their common wide chart. -/
theorem windowPathServed_of_nativeSelections (G : SheetGraph X L weight)
    {broad identify : ℕ} (broad0 : G.order + 3 ≤ broad) (identify0 : broad ≤ identify)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frameCap : Fin m → ℝ) (frameCap0 : ∀ j, 0 < frameCap j)
    (frame : ∀ R : PacketRequest m (n + q) k (Fin.append b u), (∀ j, R.maximumJoinEpsilon j ≤ frameCap j) →
      ∃ (near : Set (ComplexSpace (n + q))) (jets : ℕ), IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
        WindowServesRoomsWith W.chart G.old G.order G.power near depth jets R)
    (native : ∀ words, NativeWindowEquationSelections S W G.old G.power words) :
    WindowPathServed G.graph broad identify G.comparisonMarking := by
  refine G.windowPathServed_of_schedules broad0 identify0 (fun accuracy r => ?_) (fun accuracy r T => ?_)
  · exact preparedWindowBranchSchedule_of_nativeSelections X S.contextData.regime G.room G.wide le_rfl G.sharp
      weight0 G.outer_side G.side_top (by linarith [G.outer_large, G.outer_side]) _
      frameCap frameCap0 frame (native _)
  · exact preparedWindowBranchSchedule_of_nativeSelections X S.contextData.regime G.room G.wide le_rfl G.sharp
      (by norm_num) (by norm_num) (le_refl 4) (by norm_num) _
      frameCap frameCap0 frame (native _)

#print axioms windowPathServed_of_nativeSelections

end Hilbert16.CleanRoom.SheetGraph
