import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlFunctions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.CutCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointPair
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentEvaluation
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentExpressionRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Actual original input states in call-free middle arguments

The left ordinary endpoint transfer supplies the original internal state
as an explicit function of the old independent arguments.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

theorem original_action_input {x : Space a} (hx : x ∈ K.domain) :
    additiveBActionState C x 0 = (C.layout x).2.2.2.2.2.2.1 := by
  simp only [additiveBActionState, action_point_zero C hx, sub_self, zero_div]
  exact (K.solution_initial x hx).trans (C.input_identity x hx)

theorem original_action_output {x : Space a} (hx : x ∈ K.domain) :
    additiveBActionState C x (additiveBActionLength C x) = K.transfer x := by
  have hd : C.outerEndpoint x - (C.layout x).1 ≠ 0 := (sub_pos.mpr (C.endpoint x hx).1).ne'
  simp only [additiveBActionState, action_point_end C hx, div_self hd]
  exact (K.transfer_identity x hx).symm

variable (δ M : ℝ) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M)

def leftArgumentExpressions (T : ℝ) : Fin (segmentCount S) → CallFreeTerminalExpression a :=
  segmentFreeExpressions C δ M hδ hM T 0 0 (terminalLinearExpression (inputMap C))

def initialStateExpression (T : ℝ) (op : BoundedAnalyticOperation (segmentCount S)) :
    CallFreeTerminalExpression a := .analytic _ op (leftArgumentExpressions C δ M hδ hM T)

def middleArgumentExpressions (T reference : ℝ) (op : BoundedAnalyticOperation (segmentCount S)) :
    Fin (segmentCount S) → CallFreeTerminalExpression a :=
  segmentFreeExpressions C δ M hδ hM T reference 1 (initialStateExpression C δ M hδ hM T op)

theorem leftArgumentExpressions_eval (T : ℝ) {x : Space a} (hx : x ∈ K.domain)
    (hT : 0 ≤ T) (hL : 2 * T ≤ additiveBActionLength C x) :
    (fun k => (leftArgumentExpressions C δ M hδ hM T k).eval x) = segmentPoint C x 0 0 T := by
  apply segmentFreeExpressions_eval C δ M hδ hM T 0 0 _ hx hT hL
  change (terminalLinearExpression (inputMap C)).eval x = additiveBActionState C x 0
  rw [terminalLinearExpression_eval, original_action_input C hx]
  rfl

theorem initialStateExpression_eval (T : ℝ) (op : BoundedAnalyticOperation (segmentCount S))
    (hidentity : ∀ y ∈ K.domain, ∀ u : ℝ, 0 ≤ u → u + T ≤ additiveBActionLength C y →
      segmentPoint C y 0 u T ∈ Metric.ball op.center op.radius →
      op.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T))
    {x : Space a} (hx : x ∈ K.domain) (hT : 0 ≤ T) (hL : 2 * T ≤ additiveBActionLength C x)
    (harg : segmentPoint C x 0 0 T ∈ Metric.ball op.center op.radius) :
    (initialStateExpression C δ M hδ hM T op).eval x = additiveBActionState C x T := by
  change op.value (fun k => (leftArgumentExpressions C δ M hδ hM T k).eval x) = _
  rw [leftArgumentExpressions_eval C δ M hδ hM T hx hT hL]
  simpa only [zero_add] using hidentity x hx 0 le_rfl (by linarith only [hL, hT]) harg

theorem middleArgumentExpressions_eval (T reference : ℝ) (op : BoundedAnalyticOperation (segmentCount S))
    (hidentity : ∀ y ∈ K.domain, ∀ u : ℝ, 0 ≤ u → u + T ≤ additiveBActionLength C y →
      segmentPoint C y 0 u T ∈ Metric.ball op.center op.radius →
      op.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T))
    {x : Space a} (hx : x ∈ K.domain) (hT : 0 ≤ T) (hL : 2 * T ≤ additiveBActionLength C x)
    (harg : segmentPoint C x 0 0 T ∈ Metric.ball op.center op.radius) :
    (fun k => (middleArgumentExpressions C δ M hδ hM T reference op k).eval x) =
      segmentPoint C x reference T (additiveBActionLength C x - 2 * T) := by
  apply segmentFreeExpressions_eval C δ M hδ hM T reference 1 _ hx hT hL
  exact initialStateExpression_eval C δ M hδ hM T op hidentity hx hT hL harg

theorem middleArgumentExpressions_eventually_regular (T reference : ℝ)
    (op : BoundedAnalyticOperation (segmentCount S))
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain) (hT : 0 ≤ T)
    (hc : Tendsto (fun n => controlArguments C (x n) T) atTop (𝓝 (controlCenter δ M)))
    (hfit : ∀ᶠ n in atTop, 2 * T ≤ additiveBActionLength C (x n))
    (hleft : Tendsto (fun n => segmentPoint C (x n) 0 0 T) atTop (𝓝 op.center)) :
    ∀ᶠ n in atTop, ∀ k,
      (middleArgumentExpressions C δ M hδ hM T reference op k).RegularAt (x n) := by
  have hleftRegular := segmentFreeExpressions_eventually_regular C δ M hδ hM T 0 0
    (terminalLinearExpression (inputMap C)) x hx hc
    (Eventually.of_forall fun n => terminalLinearExpression_regular _ _)
  have hinput : ∀ᶠ n in atTop, (initialStateExpression C δ M hδ hM T op).RegularAt (x n) := by
    filter_upwards [hfit, hleftRegular, hleft.eventually (Metric.ball_mem_nhds _ op.radius_positive)] with n hn hr hb
    refine ⟨hr, ?_⟩
    rwa [leftArgumentExpressions_eval C δ M hδ hM T (hx n) hT hn]
  exact segmentFreeExpressions_eventually_regular C δ M hδ hM T reference 1 _ x hx hc hinput

end Hilbert16.RawPackets.AdditiveBActionNormalization
