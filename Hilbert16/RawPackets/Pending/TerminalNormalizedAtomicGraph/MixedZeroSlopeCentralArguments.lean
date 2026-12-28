import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEmbeddedMiddleExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedOrdinaryExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeStateRatioProjection
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The central source arguments read an independent first-endpoint state coordinate -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates} {D : MixedZeroSlopeEndpointData U}
  {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T)

namespace MixedZeroSlopeSecondaryOperationData

def centralStateInputExpression (_O : MixedZeroSlopeSecondaryOperationData T) :
    CallFreeTerminalExpression (a+(MixedFirstSourceExtra a S+1)) :=
  .coordinate (terminalExtensionNewEmbedding a (MixedFirstSourceExtra a S) 1 0)

def centralCallFreeArguments : Fin (MixedUndampedAnchorArity a S) →
    CallFreeTerminalExpression (a+(MixedFirstSourceExtra a S+1)) :=
  Fin.append (Fin.append (fun j : Fin a => .coordinate (j.castAdd (MixedFirstSourceExtra a S+1)))
    (fun _ : Fin 1 => .coordinate (O.stateRatioEmbedding
      ((if D.selection.swapped then (0 : Fin 2) else 1).natAdd a))))
    (mixedEmbeddedMiddleExpressions C U.cut O.stateRatioEmbedding O.centralStateInputExpression)

theorem centralCallFreeArguments_regular (z : Space (a+(MixedFirstSourceExtra a S+1))) :
    ∀ j, (O.centralCallFreeArguments j).RegularAt z := by
  intro j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [centralCallFreeArguments,Fin.append_left]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp [TerminalExpression.RegularAt]
  · simp only [centralCallFreeArguments,Fin.append_right]
    exact mixedEmbeddedMiddleExpressions_regular C U.cut O.stateRatioEmbedding O.centralStateInputExpression z trivial k

def centralComposedAnchor (x : Space a) : Space (MixedUndampedAnchorArity a S) :=
  Fin.append (Fin.append x ((mixedAuxiliaryGraph C D.selection.swapped).branch x)) (O.fullMiddleArguments x)

/-- The independent first endpoint state supplies the central incoming
value. Every original coefficient and the same selected auxiliary ratio
are carried in the central anchor before any new source call is imposed.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem centralCallFreeArguments_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    (fun j => (O.centralCallFreeArguments j).eval (Fin.append x (O.firstEndpointStateGraph.branch x))) =
      O.centralComposedAnchor x := by
  let z := Fin.append x (O.firstEndpointStateGraph.branch x)
  have hp := O.firstEndpointStateGraph_ratio x
  have hs : O.centralStateInputExpression.eval z = O.fullFirstValue x :=
    (congrFun (terminalExtensionNewEmbedding_projection z) 0).trans (O.firstEndpointStateGraph_value hx)
  have had := (C.admitted x).mp hx.1.1.1.1
  have hm := (mixedEmbeddedMiddleExpressions_eval C U.cut O.stateRatioEmbedding O.centralStateInputExpression z x hp
    had.1.ne' had.2.1.ne').trans (congrArg (mixedUndampedStateMiddleArguments C U.cut x) hs)
  ext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [centralCallFreeArguments,centralComposedAnchor,Fin.append_left]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa only [Fin.append_left,TerminalExpression.eval] using
        (Fin.append_left x (O.firstEndpointStateGraph.branch x) k)
    · fin_cases k
      simp only [Fin.append_right,TerminalExpression.eval]
      have hr := Fin.append_right x ((mixedReciprocalRatioGraph C).branch x)
        (if D.selection.swapped then (0 : Fin 2) else 1)
      exact (congrFun hp ((if D.selection.swapped then (0 : Fin 2) else 1).natAdd a)).trans
        (hr.trans (mixedReciprocalRatioGraph_auxiliary C D.selection.swapped x))
  · simp only [centralCallFreeArguments,centralComposedAnchor,Fin.append_right]
    exact congrFun hm k

theorem centralComposedAnchor_arguments (x : Space a) :
    U.middleCall.arguments (O.centralComposedAnchor x) = O.fullMiddleArguments x := by
  ext j
  exact Fin.append_right _ _ j

def centralArgumentExpressions : Fin (MixedUndampedAnchorArity a S) → TerminalExpression O.firstEndpointStateCalls :=
  fun j => liftCallFreeTerminal O.firstEndpointStateCalls (Function.Embedding.refl _) (O.centralCallFreeArguments j)

theorem centralArgumentExpressions_regular {z : Space (a+(MixedFirstSourceExtra a S+1))} :
    ∀ j, (O.centralArgumentExpressions j).RegularAt z :=
  fun j => (liftCallFreeTerminal_regular _ _ _ _).mpr (O.centralCallFreeArguments_regular z j)

theorem centralArgumentExpressions_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    (fun j => (O.centralArgumentExpressions j).eval (Fin.append x (O.firstEndpointStateGraph.branch x))) =
      O.centralComposedAnchor x := by
  simpa only [centralArgumentExpressions,liftCallFreeTerminal_eval,Function.Embedding.refl_apply] using
    O.centralCallFreeArguments_eval hx

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
