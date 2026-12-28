import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearStripExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # A finite scalar expression for the original independent boundary transfer -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryFiniteSource D limit)

namespace MixedBoundaryFiniteSource

def sourceMiddleExpression : TerminalExpression (mixedIntegerGraphCalls (a := a) F.source) :=
  .add (.constant F.interior.center) (.primitive 0 [])

theorem sourceMiddleExpression_eval (A : ℝ)
    (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) {x : Space a}
    (hL : (C.layout x).1 ≠ 0) :
    F.sourceMiddleExpression.eval (F.sourceGraphPoint A O x) = F.seriesMiddle A O x := by
  change F.interior.center+F.source.room.kernel.transfer
    ((mixedIntegerGraphCall F.source).arguments
      (Fin.append x (terminalExplicitBranch (F.sourceExpressions A O) x))) = _
  rw [mixedIntegerGraphCall_arguments,F.sourceExpressions_eval A O hL]
  exact add_comm _ _

def lastStripExpressions (A : ℝ) :
    Fin (1+(1+(D.spec.left.count+(D.spec.right.count+(1+D.spec.ordinaryDimension))))) →
      TerminalExpression (mixedIntegerGraphCalls (a := a) F.source) :=
  mixedLinearStripExpressions D.referenceCertificate F.normalization
    (mixedIntegerGraphCalls (a := a) F.source) (Fin.castAddEmb (MixedIntegerArity D.spec))
    D.referenceLinear A false F.sourceMiddleExpression

def scalarExpression (A : ℝ) (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) :
    TerminalExpression (mixedIntegerGraphCalls (a := a) F.source) :=
  .analytic _ (O false).operation (F.lastStripExpressions A)

theorem sourceGraphPoint_old (A : ℝ)
    (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) (x : Space a) :
    (fun j => F.sourceGraphPoint A O x ((Fin.castAddEmb (MixedIntegerArity D.spec)) j)) = x := by
  funext j
  exact Fin.append_left _ _ j

/-- The last independent strip reads the SAME source transfer and all
original coefficient copies. Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem lastStripExpressions_eval (A : ℝ)
    (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) {x : Space a}
    (hL : (C.layout x).1 ≠ 0) :
    (fun j => (F.lastStripExpressions A j).eval (F.sourceGraphPoint A O x)) =
      F.lastArguments A O x := by
  have hl : (D.referenceCertificate.layout (D.referenceLinear
      (fun j => F.sourceGraphPoint A O x ((Fin.castAddEmb (MixedIntegerArity D.spec)) j)))).1 ≠ 0 := by
    rw [F.sourceGraphPoint_old,D.referenceLinear_apply,D.reference_layout]
    exact hL
  have h := mixedLinearStripExpressions_eval D.referenceCertificate F.normalization
    (mixedIntegerGraphCalls (a := a) F.source) (Fin.castAddEmb (MixedIntegerArity D.spec))
    D.referenceLinear A false F.sourceMiddleExpression (F.sourceGraphPoint A O x) hl
  rw [F.sourceGraphPoint_old,D.referenceLinear_apply,F.sourceMiddleExpression_eval A O hL] at h
  exact h

theorem scalarExpression_eval (A : ℝ)
    (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) {x : Space a}
    (hL : (C.layout x).1 ≠ 0) :
    (F.scalarExpression A O).eval (F.sourceGraphPoint A O x) = F.seriesTransfer A O x :=
  congrArg (O false).operation.value (F.lastStripExpressions_eval A O hL)

theorem sourceMiddleExpression_regular (A : ℝ) (hA : 0 ≤ A)
    (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) {x : Space a}
    (hx : x ∈ F.finiteSourceDomain A O) :
    F.sourceMiddleExpression.RegularAt (F.sourceGraphPoint A O x) :=
  ⟨trivial,F.sourceGraph_call_admitted A hA O hx⟩

theorem lastStripExpressions_regular (A : ℝ) (hA : 0 ≤ A)
    (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) {x : Space a}
    (hx : x ∈ F.finiteSourceDomain A O) :
    ∀ j, (F.lastStripExpressions A j).RegularAt (F.sourceGraphPoint A O x) := by
  have hq : F.normalization.clock (D.referenceCertificate.layout (D.referenceLinear
      (fun j => F.sourceGraphPoint A O x ((Fin.castAddEmb (MixedIntegerArity D.spec)) j)))).1 ≠ 0 := by
    rw [F.sourceGraphPoint_old,D.referenceLinear_apply,D.reference_layout]
    exact (F.normalization.clock_positive ((C.admitted x).mp hx.1.1).1).ne'
  have hs : |(A/F.normalization.clock (D.referenceCertificate.layout (D.referenceLinear
      (fun j => F.sourceGraphPoint A O x ((Fin.castAddEmb (MixedIntegerArity D.spec)) j)))).1)*
      (D.referenceCertificate.layout (D.referenceLinear
        (fun j => F.sourceGraphPoint A O x ((Fin.castAddEmb (MixedIntegerArity D.spec)) j)))).2.1| < 1 := by
    rw [F.sourceGraphPoint_old,D.referenceLinear_apply,D.reference_layout]
    exact hx.2
  exact mixedLinearStripExpressions_regular D.referenceCertificate F.normalization
    (mixedIntegerGraphCalls (a := a) F.source) (Fin.castAddEmb (MixedIntegerArity D.spec))
    D.referenceLinear A false F.sourceMiddleExpression (F.sourceGraphPoint A O x) hq hs
      (F.sourceMiddleExpression_regular A hA O hx)

/-- The last ordinary operation is regular on the actual open old domain,
before graph substitution is used to differentiate the full identity.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778. -/
theorem scalarExpression_regular (A : ℝ) (hA : 0 ≤ A)
    (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) {x : Space a}
    (hx : x ∈ F.finiteSourceDomain A O) :
    (F.scalarExpression A O).RegularAt (F.sourceGraphPoint A O x) := by
  refine ⟨F.lastStripExpressions_regular A hA O hx,?_⟩
  rw [F.lastStripExpressions_eval A O ((C.admitted x).mp hx.1.1).1.ne']
  exact hx.1.2.2

end MixedBoundaryFiniteSource
end Hilbert16.RawPackets
