import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRatioStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateDerivatives
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PositiveTerminalGraphs
/-! # Full branch derivatives after adjoining the middle ratio -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
  {d calls : ℕ} (P : Fin calls → PrimitiveCall (a + d))

theorem additiveAMiddleRatioStateGraph_partials_regular (A : ℝ) (hA : 1 < A) (G : RegularGraph a d)
    (hbase : G.base ⊆ additiveAMiddleCutDomain C A)
    (H : Fin a → Fin d → TerminalExpression P)
    (hH : ∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z)
    (z : Space (a + (d + 1))) (hz : z ∈ (additiveAMiddleRatioStateGraph C P A hA G hbase).ambient) :
    ∀ i j, (terminalStateBranchPartials H (additiveAMiddleRatioFamily C P A) i j).RegularAt z :=
  terminalStateBranchPartials_regular H _ z (hH _ hz.1.1)
    (additiveAMiddleRatioFamily_regular C P A G hbase _ hz.1)

/-- Every old implicit term and the middle ratio derivative are retained
in the finite branch formulas, on the original open argument domain.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem additiveAMiddleRatioStateGraph_partials_derivative (A : ℝ) (hA : 1 < A) (G : RegularGraph a d)
    (hbase : G.base ⊆ additiveAMiddleCutDomain C A)
    (H : Fin a → Fin d → TerminalExpression P)
    (hH : ∀ x ∈ G.base, ∀ i j, (H i j).eval (Fin.append x (G.branch x)) =
      fderiv ℝ G.branch x (Pi.single i 1) j)
    {x : Space a} (hx : x ∈ G.base) (i : Fin a) (j : Fin (d + 1)) :
    (terminalStateBranchPartials H (additiveAMiddleRatioFamily C P A) i j).eval
      (Fin.append x ((additiveAMiddleRatioStateGraph C P A hA G hbase).branch x)) =
      fderiv ℝ (additiveAMiddleRatioStateGraph C P A hA G hbase).branch x (Pi.single i 1) j :=
  terminalStateBranchPartials_derivative (additiveAMiddleRatioBaseGraph C A G hbase) H hH
    _ (additiveAMiddleRatioFamily_regular C P A G hbase) hx i j

end Hilbert16.RawPackets
