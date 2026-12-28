import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LinearCallFreePullback
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalLinearCompatibility
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Both normalized reciprocal clocks retain all original independent coordinates -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} (D : MixedBoundaryClockData C sequence)

namespace MixedBoundaryClockData

def reciprocalExpressions (j : Fin 2) : CallFreeTerminalExpression a :=
  linearPullbackTerminal D.referenceLinear (mixedReciprocalRatios D.referenceCertificate j)
    (mixedReciprocalRatios_linearCompatible D.referenceCertificate j)

theorem reciprocalExpressions_regular {x : Space a} (hx : x ∈ K.domain) :
    ∀ j, (D.reciprocalExpressions j).RegularAt x := by
  have hpos := D.arguments_positive hx
  intro j
  apply (linearPullbackTerminal_regular _ _ _ _).mpr
  rw [D.referenceLinear_apply]
  apply mixedReciprocalRatios_regular_of_nonzero
  · rw [D.reference_layout]; exact hpos.1.ne'
  · rw [D.reference_layout]; exact hpos.2.ne'

def reciprocalGraph : RegularGraph a 2 :=
  terminalExplicitGraph K.domain K.domain_open D.reciprocalExpressions
    (fun _ hx => D.reciprocalExpressions_regular hx)

def reciprocalEquations (j : Fin 2) : CallFreeTerminalExpression (a+2) :=
  terminalExplicitGraphExpression Fin.elim0 D.reciprocalExpressions j

theorem reciprocalEquations_finite {z : Space (a+2)} (hz : z ∈ D.reciprocalGraph.ambient) :
    ∀ j, (D.reciprocalEquations j).RegularAt z ∧
      (D.reciprocalEquations j).eval z = D.reciprocalGraph.equation z j := by
  intro j
  exact ⟨terminalExplicitGraphExpression_regular _ _ z j (D.reciprocalExpressions_regular hz j),
    terminalExplicitGraphExpression_eval _ _ z j⟩

/-- The old tuple is mapped linearly in full, while the two new reciprocal
coordinates remain independent coordinates of the extended ambient space.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
def reciprocalLinear : Space (a+2) →L[ℝ] Space (MixedOriginalArity D.spec+2) :=
  terminalAppendCLM (D.referenceLinear.comp (firstBlockCLM a 2)) (lastBlockCLM a 2)

theorem reciprocalLinear_branch (x : Space a) :
    D.reciprocalLinear (Fin.append x (D.reciprocalGraph.branch x)) =
      terminalGraphLift (mixedReciprocalRatios D.referenceCertificate) (D.referencePoint x) := by
  have hr : D.reciprocalGraph.branch x =
      terminalExplicitBranch (mixedReciprocalRatios D.referenceCertificate) (D.referencePoint x) := by
    funext j
    exact (linearPullbackTerminal_eval _ _ _ x).trans
      (congrArg (mixedReciprocalRatios D.referenceCertificate j).eval (D.referenceLinear_apply x))
  simp only [reciprocalLinear,terminalAppendCLM_apply,ContinuousLinearMap.comp_apply,
    terminal_firstBlock_append,terminal_lastBlock_append,D.referenceLinear_apply,hr]
  rfl

end MixedBoundaryClockData
end Hilbert16.RawPackets
