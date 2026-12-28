import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ActualMiddleExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlFunctions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentExpressionRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Open old domains for the actual middle argument graph

All graph restrictions are actual regular expression and independent call
domain conditions. The original arguments and input states are retained.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (δ M : ℝ) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) (T reference : ℝ)
  (op : BoundedAnalyticOperation (segmentCount S))

def middleExpressionPrebase : Set (Space a) :=
  ((K.domain ∩ {x | 2 * T < additiveBActionLength C x}) ∩
    {x | ∀ k, (middleArgumentExpressions C δ M hδ hM T reference op k).RegularAt x}) ∩
    {x | (initialStateExpression C δ M hδ hM T op).RegularAt x}

theorem middleExpressionPrebase_open : IsOpen (middleExpressionPrebase C δ M hδ hM T reference op) := by
  have hl : Continuous (additiveBActionLength C) := (outerMap C - innerMap C).continuous
  have hr : IsOpen {x | ∀ k,
      (middleArgumentExpressions C δ M hδ hM T reference op k).RegularAt x} := by
    simpa only [setOf_forall] using isOpen_iInter_of_finite (fun k =>
      terminalExpression_regular_open (middleArgumentExpressions C δ M hδ hM T reference op k))
  exact ((K.domain_open.inter (isOpen_lt continuous_const hl)).inter hr).inter
    (terminalExpression_regular_open (initialStateExpression C δ M hδ hM T op))

variable {χ : Space S.slow.count} {η : Space S.ordinaryDimension} {δ₀ : ℝ}
  {R : SegmentFieldRoom S reference χ η δ₀ M} (Q : SegmentKernel R)

def middleExpressionBase : Set (Space a) :=
  middleExpressionPrebase C δ M hδ hM T reference op ∩
    (terminalExplicitBranch (middleArgumentExpressions C δ M hδ hM T reference op)) ⁻¹' Q.room.domain

theorem middleExpressionBase_open : IsOpen (middleExpressionBase C δ M hδ hM T reference op Q) := by
  have hc : ContinuousOn (terminalExplicitBranch (middleArgumentExpressions C δ M hδ hM T reference op))
      (middleExpressionPrebase C δ M hδ hM T reference op) := by
    intro x hx
    exact (AnalyticAt.pi fun k => Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval
      (middleArgumentExpressions C δ M hδ hM T reference op k) (hx.1.2 k)).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage (middleExpressionPrebase_open C δ M hδ hM T reference op)
    Q.room.kernel.domain_open

theorem middleExpressionBase_arguments (hT : 0 ≤ T)
    (hidentity : ∀ y ∈ K.domain, ∀ u : ℝ, 0 ≤ u → u + T ≤ additiveBActionLength C y →
      segmentPoint C y 0 u T ∈ Metric.ball op.center op.radius →
      op.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T))
    {x : Space a} (hx : x ∈ middleExpressionBase C δ M hδ hM T reference op Q) :
    terminalExplicitBranch (middleArgumentExpressions C δ M hδ hM T reference op) x =
      segmentPoint C x reference T (additiveBActionLength C x - 2 * T) := by
  have harg : segmentPoint C x 0 0 T ∈ Metric.ball op.center op.radius := by
    have h := hx.1.2.2
    rwa [leftArgumentExpressions_eval C δ M hδ hM T hx.1.1.1.1 hT hx.1.1.1.2.le] at h
  exact middleArgumentExpressions_eval C δ M hδ hM T reference op hidentity hx.1.1.1.1 hT
    hx.1.1.1.2.le harg

theorem middleExpressionBase_eventually (hT : 0 ≤ T)
    (hidentity : ∀ y ∈ K.domain, ∀ u : ℝ, 0 ≤ u → u + T ≤ additiveBActionLength C y →
      segmentPoint C y 0 u T ∈ Metric.ball op.center op.radius →
      op.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T))
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hc : Tendsto (fun n => controlArguments C (x n) T) atTop (𝓝 (controlCenter δ M)))
    (hfit : ∀ᶠ n in atTop, 2 * T < additiveBActionLength C (x n))
    (hleft : Tendsto (fun n => segmentPoint C (x n) 0 0 T) atTop (𝓝 op.center))
    (hcall : ∀ᶠ n in atTop, segmentPoint C (x n) reference T
      (additiveBActionLength C (x n) - 2 * T) ∈ Q.room.domain) :
    ∀ᶠ n in atTop, x n ∈ middleExpressionBase C δ M hδ hM T reference op Q := by
  have hfit' := hfit.mono fun _ hn => hn.le
  have hm := middleArgumentExpressions_eventually_regular C δ M hδ hM T reference op x hx hT hc hfit' hleft
  have hl := segmentFreeExpressions_eventually_regular C δ M hδ hM T 0 0
    (terminalLinearExpression (inputMap C)) x hx hc
    (Eventually.of_forall fun n => terminalLinearExpression_regular _ _)
  filter_upwards [hfit, hm, hl, hleft.eventually (Metric.ball_mem_nhds _ op.radius_positive), hcall]
    with n hf hm hl harg hcall
  refine ⟨⟨⟨⟨hx n, hf⟩, hm⟩, hl, ?_⟩, ?_⟩
  · rwa [leftArgumentExpressions_eval C δ M hδ hM T (hx n) hT hf.le]
  · change (fun k => (middleArgumentExpressions C δ M hδ hM T reference op k).eval (x n)) ∈ Q.room.domain
    rw [middleArgumentExpressions_eval C δ M hδ hM T reference op hidentity (hx n) hT hf.le harg]
    exact hcall

def middleExpressionGraph : RegularGraph a (segmentCount S) :=
  terminalExplicitGraph (middleExpressionBase C δ M hδ hM T reference op Q)
    (middleExpressionBase_open C δ M hδ hM T reference op Q)
    (middleArgumentExpressions C δ M hδ hM T reference op) (fun x hx => hx.1.1.2)

end Hilbert16.RawPackets.AdditiveBActionNormalization
