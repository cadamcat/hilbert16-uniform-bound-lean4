import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalFirstEndpointJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalMiddleExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Ordinary endpoint values inside finite undamped argument expressions -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.Graphs

abbrev MixedUndampedAnchorArity (a : ℕ) (S : MixedSpec) := (a+1)+MixedOriginalArity S
abbrev MixedUndampedGraphExtra (a : ℕ) (S : MixedSpec) := 2+MixedUndampedAnchorArity a S

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

def mixedUndampedFirstValueExpression (A : ℝ) (L : BoundedAnalyticOperation a) :
    CallFreeTerminalExpression (a+2) :=
  .analytic a L (mixedReciprocalFirstEndpointExpressions C A)

theorem mixedUndampedFirstValueExpression_eval (A : ℝ) (L : BoundedAnalyticOperation a)
    {x : Space a} (hx : x ∈ K.domain) :
    (mixedUndampedFirstValueExpression C A L).eval (terminalGraphLift (mixedReciprocalRatios C) x) =
      L.value (mixedUndampedLeftArguments C A x) := by
  change L.value _ = _
  rw [mixedReciprocalFirstEndpointExpressions_eval C A hx]
  unfold mixedUndampedLeftArguments mixedDampedEndpointArguments
  rw [(mixedEndpointTime_endpoints _).1,K.solution_initial x hx,C.input_identity x hx]
  rfl

theorem mixedUndampedFirstValueExpression_regular (A : ℝ) (L : BoundedAnalyticOperation a)
    {x : Space a} (hx : x ∈ K.domain)
    (hb : mixedUndampedLeftArguments C A x ∈ ball L.center L.radius) :
    (mixedUndampedFirstValueExpression C A L).RegularAt (terminalGraphLift (mixedReciprocalRatios C) x) := by
  refine ⟨mixedReciprocalFirstEndpointExpressions_regular C A _,?_⟩
  rw [mixedReciprocalFirstEndpointExpressions_eval C A hx]
  unfold mixedDampedEndpointArguments
  rw [(mixedEndpointTime_endpoints _).1,K.solution_initial x hx,C.input_identity x hx]
  exact hb

def mixedUndampedAnchorExpressions (A : ℝ) (swapped : Bool) (L : BoundedAnalyticOperation a) :
    Fin (MixedUndampedAnchorArity a S) → CallFreeTerminalExpression (a+2) :=
  Fin.append (Fin.append (fun j : Fin a => .coordinate (j.castAdd 2))
    (fun _ : Fin 1 => .coordinate ((if swapped then (0 : Fin 2) else 1).natAdd a)))
    (mixedReciprocalMiddleExpressions C A (mixedUndampedFirstValueExpression C A L))

theorem mixedUndampedAnchorExpressions_regular (A : ℝ) (swapped : Bool) (L : BoundedAnalyticOperation a)
    {z : Space (a+2)} (hz : (mixedUndampedFirstValueExpression C A L).RegularAt z) :
    ∀ j, (mixedUndampedAnchorExpressions C A swapped L j).RegularAt z := by
  intro j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [mixedUndampedAnchorExpressions,Fin.append_left]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp [TerminalExpression.RegularAt]
  · simp only [mixedUndampedAnchorExpressions,Fin.append_right]
    exact mixedReciprocalMiddleExpressions_regular C A _ z hz k

variable {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}
  (U : MixedUndampedPreparedSource C V limit r rates)

def mixedUndampedCompositeAnchor (swapped : Bool) (L : BoundedAnalyticOperation a) (x : Space a) :
    Space (MixedUndampedAnchorArity a S) :=
  Fin.append (Fin.append x ((mixedAuxiliaryGraph C swapped).branch x))
    (mixedUndampedCompositeArguments (S := S) C U.cut L x)

/-- The whole old and auxiliary tuple accompanies the actual composed
middle arguments. Its state is the first ordinary value, still independent
of the clock and coefficient copies. Source: 10-terminal.tex:890–945;
11-counting.tex:724–778,838–871. -/
theorem mixedUndampedAnchorExpressions_eval (swapped : Bool) (L : BoundedAnalyticOperation a)
    {x : Space a} (hx : x ∈ K.domain) :
    (fun j => (mixedUndampedAnchorExpressions C U.cut swapped L j).eval
      (terminalGraphLift (mixedReciprocalRatios C) x)) = mixedUndampedCompositeAnchor C U swapped L x := by
  have had := (C.admitted x).mp hx
  have hm := mixedReciprocalMiddleExpressions_eval C U.cut
    (mixedUndampedFirstValueExpression C U.cut L) x had.1.ne' had.2.1.ne'
  rw [mixedUndampedFirstValueExpression_eval C U.cut L hx] at hm
  have hmiddle : (fun j => (mixedReciprocalMiddleExpressions C U.cut
      (mixedUndampedFirstValueExpression C U.cut L) j).eval (terminalGraphLift (mixedReciprocalRatios C) x)) =
      mixedUndampedCompositeArguments (S := S) C U.cut L x := hm
  ext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [mixedUndampedAnchorExpressions,mixedUndampedCompositeAnchor,Fin.append_left]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [Fin.append_left,TerminalExpression.eval,terminalGraphLift,Fin.append_left]
    · simp only [Fin.append_right,TerminalExpression.eval,terminalGraphLift,Fin.append_right]
      exact mixedReciprocalRatioGraph_auxiliary C swapped x
  · simp only [mixedUndampedAnchorExpressions,mixedUndampedCompositeAnchor,Fin.append_right]
    exact congrFun hmiddle k

theorem mixedUndampedCompositeAnchor_arguments (swapped : Bool) (L : BoundedAnalyticOperation a) (x : Space a) :
    U.middleCall.arguments (mixedUndampedCompositeAnchor C U swapped L x) =
      mixedUndampedCompositeArguments (S := S) C U.cut L x := by
  ext j
  exact Fin.append_right _ _ j

end Hilbert16.RawPackets
