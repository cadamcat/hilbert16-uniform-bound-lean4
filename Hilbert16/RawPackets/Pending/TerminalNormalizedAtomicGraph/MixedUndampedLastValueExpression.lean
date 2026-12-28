import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointKernelExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedOrdinaryExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSourceGraph
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The full undamped transfer as one finite terminal expression -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}
  (U : MixedUndampedPreparedSource C V limit r rates)

def mixedUndampedSourceValueExpression : TerminalExpression (mixedUndampedSourceCalls C U) :=
  terminalAppendedSourceValue (Fin.elim0 : Fin 0 → PrimitiveCall (a+2)) U.middleCall

def mixedUndampedLastArguments (j : Fin a) : TerminalExpression (mixedUndampedSourceCalls C U) :=
  mixedEndpointKernelExpressions C (mixedUndampedSourceCalls C U) U.cut false
    (terminalExtensionOldEmbedding a 2 (MixedUndampedAnchorArity a S))
    (mixedUndampedSourceValueExpression C U) j

def mixedUndampedLastValueExpression (R : BoundedAnalyticOperation a) :
    TerminalExpression (mixedUndampedSourceCalls C U) :=
  .analytic a R (mixedUndampedLastArguments C U)

theorem mixedUndampedSourceValueExpression_regular (swapped : Bool) (L : BoundedAnalyticOperation a)
    {z : Space (a+MixedUndampedGraphExtra a S)} (hz : z ∈ (mixedUndampedSourceGraph C U swapped L).ambient) :
    (mixedUndampedSourceValueExpression C U).RegularAt z :=
  (terminalAppendedSourceValue_regular _ U.middleCall z).mpr hz.2

theorem mixedUndampedSourceValueExpression_eval (swapped : Bool) (L : BoundedAnalyticOperation a)
    {x : Space a} (hx : x ∈ mixedUndampedSourceDomain C U L) :
    (mixedUndampedSourceValueExpression C U).eval
      (Fin.append x ((mixedUndampedSourceGraph C U swapped L).branch x)) =
        mixedUndampedCompositeMiddle C U L x := by
  rw [mixedUndampedSourceValueExpression,terminalAppendedSourceValue_eval,
    mixedUndampedSourceGraph_anchor C U swapped L hx,mixedUndampedCompositeAnchor_arguments C U]
  rfl

theorem mixedUndampedLastArguments_regular (swapped : Bool) (L : BoundedAnalyticOperation a)
    {z : Space (a+MixedUndampedGraphExtra a S)} (hz : z ∈ (mixedUndampedSourceGraph C U swapped L).ambient) :
    ∀ j, (mixedUndampedLastArguments C U j).RegularAt z :=
  mixedEndpointKernelExpressions_regular C (mixedUndampedSourceCalls C U) U.cut false _ _ z
    (mixedUndampedSourceValueExpression_regular C U swapped L hz)

/-- The last finite expression reads the SAME source transfer. Its
old independent argument vector is the sequential last-endpoint vector.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem mixedUndampedLastArguments_eval (swapped : Bool) (L : BoundedAnalyticOperation a)
    {x : Space a} (hx : x ∈ mixedUndampedSourceDomain C U L) :
    (fun j => (mixedUndampedLastArguments C U j).eval
      (Fin.append x ((mixedUndampedSourceGraph C U swapped L).branch x))) =
        mixedUndampedRightArguments C U L x := by
  have had := (C.admitted x).mp hx.1.1.1
  have h := mixedEndpointKernelExpressions_eval C (mixedUndampedSourceCalls C U) U.cut false
    (terminalExtensionOldEmbedding a 2 (MixedUndampedAnchorArity a S))
    (mixedUndampedSourceValueExpression C U) _ x (mixedUndampedSourceGraph_ratio C U swapped L x)
    had.1.ne' had.2.1.ne'
  rw [mixedUndampedSourceValueExpression_eval C U swapped L hx] at h
  exact h

theorem mixedUndampedLastValueExpression_eval (swapped : Bool) (op : Bool → BoundedAnalyticOperation a)
    {x : Space a} (hx : x ∈ mixedUndampedSourceDomain C U (op true)) :
    (mixedUndampedLastValueExpression C U (op false)).eval
      (Fin.append x ((mixedUndampedSourceGraph C U swapped (op true)).branch x)) =
        mixedUndampedCompositeTransfer C U op x := by
  change (op false).value _ = _
  rw [mixedUndampedLastArguments_eval C U swapped (op true) hx]
  rfl

theorem mixedUndampedLastValueExpression_regular (swapped : Bool) (op : Bool → BoundedAnalyticOperation a)
    {x : Space a} (hx : x ∈ mixedUndampedCompositeDomain C U op) :
    (mixedUndampedLastValueExpression C U (op false)).RegularAt
      (Fin.append x ((mixedUndampedSourceGraph C U swapped (op true)).branch x)) := by
  have hbase := (mixedUndampedSourceGraph_base C U swapped (op true) x).mpr hx.1
  refine ⟨mixedUndampedLastArguments_regular C U swapped (op true)
    ((mixedUndampedSourceGraph C U swapped (op true)).tied x hbase).1,?_⟩
  rw [mixedUndampedLastArguments_eval C U swapped (op true) hx.1]
  exact hx.2

end Hilbert16.RawPackets
