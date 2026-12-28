import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LinearCallFreePullback
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAuxiliaryGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCallAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeStateRatioProjection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReciprocalGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearMiddleExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Independent first-endpoint states supply the actual central source arguments -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalAnnuli

abbrev MixedBoundaryLargeAnchorArity (a : ℕ) (S : MixedSpec) := (a+1)+MixedOriginalArity S

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}
  {T : MixedBoundaryLargeEndpointData F} {B : MixedBoundaryLargeSecondaryCallData T}
  (O : MixedBoundaryLargeSecondaryOperationData B)

namespace MixedBoundaryLargeSecondaryOperationData

def centralStateInputExpression (_O : MixedBoundaryLargeSecondaryOperationData B) :
    CallFreeTerminalExpression (a+(MixedBoundaryFirstSourceExtra a D.spec+1)) :=
  .coordinate (terminalExtensionNewEmbedding a (MixedBoundaryFirstSourceExtra a D.spec) 1 0)

def stateReciprocalLinear : Space (a+(MixedBoundaryFirstSourceExtra a D.spec+1)) →L[ℝ]
    Space (MixedOriginalArity D.spec+2) :=
  D.reciprocalLinear.comp (ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj (O.stateRatioEmbedding j)))

theorem stateReciprocalLinear_branch (x : Space a) :
    O.stateReciprocalLinear (Fin.append x (O.firstEndpointStateGraph.branch x)) =
      terminalGraphLift (mixedReciprocalRatios D.referenceCertificate) (D.referencePoint x) := by
  change D.reciprocalLinear (fun j => (Fin.append x (O.firstEndpointStateGraph.branch x))
    (O.stateRatioEmbedding j)) = _
  rw [O.firstEndpointStateGraph_ratio x]
  exact D.reciprocalLinear_branch x

def centralCallFreeArguments : Fin (MixedBoundaryLargeAnchorArity a D.spec) →
    CallFreeTerminalExpression (a+(MixedBoundaryFirstSourceExtra a D.spec+1)) :=
  Fin.append (Fin.append (fun j : Fin a => .coordinate (j.castAdd (MixedBoundaryFirstSourceExtra a D.spec+1)))
    (fun _ : Fin 1 => .coordinate (O.stateRatioEmbedding ((0 : Fin 2).natAdd a))))
    (mixedLinearMiddleExpressions D.referenceCertificate F.cut O.stateReciprocalLinear O.centralStateInputExpression)

theorem centralCallFreeArguments_regular (z : Space (a+(MixedBoundaryFirstSourceExtra a D.spec+1))) :
    ∀ j, (O.centralCallFreeArguments j).RegularAt z := by
  intro j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [centralCallFreeArguments,Fin.append_left]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp [TerminalExpression.RegularAt]
  · simp only [centralCallFreeArguments,Fin.append_right]
    exact mixedLinearMiddleExpressions_regular D.referenceCertificate F.cut O.stateReciprocalLinear
      O.centralStateInputExpression z trivial k

def centralComposedAnchor (x : Space a) : Space (MixedBoundaryLargeAnchorArity a D.spec) :=
  Fin.append (Fin.append x (D.largeAuxiliaryGraph.branch x)) (O.fullMiddleArguments x)

theorem normalizedReciprocal_auxiliary (_O : MixedBoundaryLargeSecondaryOperationData B) (x : Space a) :
    D.reciprocalGraph.branch x 0 = D.largeAuxiliaryGraph.branch x 0 := by
  change (D.reciprocalExpressions 0).eval x = D.largeRatioExpression.eval x
  rw [MixedBoundaryClockData.reciprocalExpressions,linearPullbackTerminal_eval,D.referenceLinear_apply]
  change (mixedAuxiliaryExpression D.referenceCertificate true).eval (D.referencePoint x) = _
  rw [mixedAuxiliaryExpression_eval,D.reference_layout,D.largeRatioExpression_eval]
  rfl

/-- The actual first endpoint output enters the central field through
its independent state coordinate. All original arguments and the SAME
normalized auxiliary ratio remain literal anchor coordinates.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem centralCallFreeArguments_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    (fun j => (O.centralCallFreeArguments j).eval (Fin.append x (O.firstEndpointStateGraph.branch x))) =
      O.centralComposedAnchor x := by
  let z := Fin.append x (O.firstEndpointStateGraph.branch x)
  have hp := O.firstEndpointStateGraph_ratio x
  have hs : O.centralStateInputExpression.eval z = O.fullFirstValue x :=
    (congrFun (terminalExtensionNewEmbedding_projection z) 0).trans (O.firstEndpointStateGraph_value hx)
  have hpos := D.arguments_positive hx.1.1.1.1
  have hL : (D.referenceCertificate.layout (D.referencePoint x)).1 ≠ 0 := by
    rw [D.reference_layout]; exact hpos.1.ne'
  have hW : (D.referenceCertificate.layout (D.referencePoint x)).2.1 ≠ 0 := by
    rw [D.reference_layout]; exact hpos.2.ne'
  have hm := mixedLinearMiddleExpressions_eval D.referenceCertificate F.cut O.stateReciprocalLinear
    O.centralStateInputExpression z (D.referencePoint x) (O.stateReciprocalLinear_branch x) hL hW
  rw [D.reference_layout,hs] at hm
  ext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [centralCallFreeArguments,centralComposedAnchor,Fin.append_left]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa only [Fin.append_left,TerminalExpression.eval] using
        (Fin.append_left x (O.firstEndpointStateGraph.branch x) k)
    · fin_cases k
      simp only [Fin.append_right,TerminalExpression.eval]
      exact (congrFun hp ((0 : Fin 2).natAdd a)).trans
        ((Fin.append_right x (D.reciprocalGraph.branch x) 0).trans (O.normalizedReciprocal_auxiliary x))
  · simp only [centralCallFreeArguments,centralComposedAnchor,Fin.append_right]
    exact congrFun hm k

theorem centralComposedAnchor_arguments (x : Space a) :
    F.middleCall.arguments (O.centralComposedAnchor x) = O.fullMiddleArguments x := by
  ext j
  exact Fin.append_right _ _ j

def centralArgumentExpressions : Fin (MixedBoundaryLargeAnchorArity a D.spec) →
    TerminalExpression O.firstEndpointStateCalls :=
  fun j => liftCallFreeTerminal O.firstEndpointStateCalls (Function.Embedding.refl _) (O.centralCallFreeArguments j)

theorem centralArgumentExpressions_regular {z : Space (a+(MixedBoundaryFirstSourceExtra a D.spec+1))} :
    ∀ j, (O.centralArgumentExpressions j).RegularAt z :=
  fun j => (liftCallFreeTerminal_regular _ _ _ _).mpr (O.centralCallFreeArguments_regular z j)

theorem centralArgumentExpressions_eval {x : Space a} (hx : x ∈ O.fullDomain) :
    (fun j => (O.centralArgumentExpressions j).eval (Fin.append x (O.firstEndpointStateGraph.branch x))) =
      O.centralComposedAnchor x := by
  simpa only [centralArgumentExpressions,liftCallFreeTerminal_eval,Function.Embedding.refl_apply] using
    O.centralCallFreeArguments_eval hx

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
