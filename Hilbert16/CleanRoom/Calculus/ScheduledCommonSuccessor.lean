import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.ScheduledCommonServices
import Hilbert16.CleanRoom.Calculus.ScheduledCommonFar
import Hilbert16.CleanRoom.Calculus.ScheduledCommonSolved
/-! # The common frame at the next chart depth

The same equation readings supply the real branch jets, the complex
root comparison and the independent sheet estimates. Use the actual
recorded graph throughout.
Source: `04-calculus.tex:46–77,223–241,663–694,795–869,927–939,1077–1087`. -/

noncomputable section

namespace Hilbert16.CleanRoom.SheetGraph

open Set Hilbert16.Blueprint JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {X : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P}
  {weight : ℝ} {near : Set (ComplexSpace (n + q))}

theorem commonSuccessor (G : SheetGraph X L weight) (weight0 : 0 ≤ weight)
    (fixed : CommonFrameRooms V near) (equations : CommonEquationSelections S V)
    (mark : G.old = V.mark) (wide : G.power = V.power) (order : V.order ≤ G.order)
    {C : PacketCore G.graph.Lift F n b} (chart : ServedChart C) (frame : chart.chart = G.wideChartCore)
    (marks : chart.mark = fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
    (identifies : chart.order = 7) (power : chart.power ≤ 2 + (min 4 G.outer - 2) / 3) :
    ∃ U, CommonFrameRooms chart U := by
  have points := equations.points fixed.service X
  have roots := G.commonBranchServices fixed equations mark wide order weight0 G.outer_side G.side_top
    (G.outer_large.trans G.outer_side).le
  have reads : G.CommonBranchServices 0 4 3 := G.commonBranchServices fixed equations mark wide order
    (by norm_num) (by norm_num) le_rfl (by norm_num)
  have sheets := G.commonSheets G.wideSheetRoom points (G.commonBranchWindows roots) (G.commonBranchWindows reads)
  exact G.commonSolvedFrame weight0 fixed points mark wide order sheets chart frame marks identifies power

end Hilbert16.CleanRoom.SheetGraph
