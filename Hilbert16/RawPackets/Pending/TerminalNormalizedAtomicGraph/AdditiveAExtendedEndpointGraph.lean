import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointParameterJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointRatioExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
/-! # One regular graph for actual action endpoints and positive profile ratios -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAExtendedEndpointGraph (A : ℝ) (hA : 1 < A) : RegularGraph a (3 + 2) := by
  let G := terminalRegularGraphExtension (additiveAActionLogGraph C A hA)
    (additiveAEndpointRatioExpressions C A) (additiveAEndpointRatioExpressions_regular C A)
  let V := terminalFlattenCoordinates a 3 2 ⁻¹' (additiveAEndpointRatioGraph C A).ambient
  have hV : IsOpen V := (additiveAEndpointRatioGraph C A).ambient_open.preimage
    (terminalFlattenCoordinates a 3 2).continuous
  apply terminalRegularGraphWithin G V hV
  intro x hx
  change terminalFlattenCoordinates a 3 2 (Fin.append x
    (Fin.append (additiveAActionLogBranch C A x)
      (terminalExplicitBranch (additiveAEndpointRatioExpressions C A)
        (terminalBranchLift (additiveAActionLogBranch C A) x)))) ∈ (additiveAEndpointRatioGraph C A).ambient
  rw [terminalFlattenCoordinates_append]
  exact (additiveAEndpointRatioGraph_actual_tied C A hA hx).1

theorem additiveAExtendedEndpointGraph_base (A : ℝ) (hA : 1 < A) :
    (additiveAExtendedEndpointGraph C A hA).base = additiveAMiddleCutDomain C A := rfl

theorem additiveAExtendedEndpointGraph_flatten (A : ℝ) (hA : 1 < A) (x : Space a) :
    terminalFlattenCoordinates a 3 2 (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) =
      additiveAEndpointGraphLift C A x := by
  change terminalFlattenCoordinates a 3 2 (Fin.append x
    (Fin.append (additiveAActionLogBranch C A x)
      (terminalExplicitBranch (additiveAEndpointRatioExpressions C A)
        (terminalBranchLift (additiveAActionLogBranch C A) x)))) = _
  rw [terminalFlattenCoordinates_append]
  rfl

theorem additiveAExtendedEndpointGraph_ratio_ambient (A : ℝ) (hA : 1 < A)
    {z : Space (a + (3 + 2))} (hz : z ∈ (additiveAExtendedEndpointGraph C A hA).ambient) :
    terminalFlattenCoordinates a 3 2 z ∈ (additiveAEndpointRatioGraph C A).ambient := hz.2

def additiveAExtendedEndpointEquations (A : ℝ) : Fin (3 + 2) → CallFreeTerminalExpression (a + (3 + 2)) :=
  terminalExtensionEquationExpressions (additiveAActionLogExpressions C A) (additiveAEndpointRatioExpressions C A)

/-- The actual logarithmic endpoint and positive-ratio equations belong
to ONE regular graph over the old open argument domain. Both strict
independent positivity and the original endpoint restrictions survive.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem additiveAExtendedEndpointEquations_finite (A : ℝ) (hA : 1 < A)
    (z : Space (a + (3 + 2))) (hz : z ∈ (additiveAExtendedEndpointGraph C A hA).ambient) :
    ∀ j, (additiveAExtendedEndpointEquations C A j).RegularAt z ∧
      (additiveAExtendedEndpointEquations C A j).eval z = (additiveAExtendedEndpointGraph C A hA).equation z j :=
  terminalExtensionEquationExpressions_finite (additiveAActionLogGraph C A hA)
    (additiveAActionLogExpressions C A) (fun z _ j => additiveAActionLogGraph_finite_equations C A hA z j)
    (additiveAEndpointRatioExpressions C A) (additiveAEndpointRatioExpressions_regular C A) z hz.1

end Hilbert16.RawPackets
