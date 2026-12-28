import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ActualMiddleExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ComposedSegmentExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlFunctions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.MiddleExpressionBase
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.MiddleExpressionGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.RightTransferExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentExpressionRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Open regular room for the full original transfer composition

The final ordinary room is imposed on the actual right arguments. It is
open and contains a tail of the original sequence.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (δ M : ℝ) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) (T reference : ℝ)
  (leftOp rightOp : BoundedAnalyticOperation (segmentCount S))
  {χ : Space S.slow.count} {η : Space S.ordinaryDimension} {δ₀ : ℝ}
  {R : SegmentFieldRoom S reference χ η δ₀ M} (Q : SegmentKernel R)

def composedTransferBase : Set (Space a) :=
  middleExpressionBase C δ M hδ hM T reference leftOp Q ∩
    (terminalGraphLift (middleArgumentExpressions C δ M hδ hM T reference leftOp)) ⁻¹'
      {z | (composedTransferExpression C δ M hδ hM T reference Q rightOp).RegularAt z}

theorem composedTransferBase_open :
    IsOpen (composedTransferBase C δ M hδ hM T reference leftOp rightOp Q) := by
  have hc : ContinuousOn (terminalGraphLift (middleArgumentExpressions C δ M hδ hM T reference leftOp))
      (middleExpressionBase C δ M hδ hM T reference leftOp Q) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [terminalGraphLift, Fin.append_left] using
        (continuous_apply j : Continuous (fun x : Space a => x j)).continuousAt
    · simpa only [terminalGraphLift, Fin.append_right, terminalExplicitBranch] using
        (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval
          (middleArgumentExpressions C δ M hδ hM T reference leftOp j) (hx.1.1.2 j)).continuousAt
  exact hc.isOpen_inter_preimage (middleExpressionBase_open C δ M hδ hM T reference leftOp Q)
    (terminalExpression_regular_open (composedTransferExpression C δ M hδ hM T reference Q rightOp))

theorem composedTransfer_regular_eventually
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom) (hT : 0 ≤ T)
    (hleftId : ∀ y ∈ K.domain, ∀ u : ℝ, 0 ≤ u → u + T ≤ additiveBActionLength C y →
      segmentPoint C y 0 u T ∈ Metric.ball leftOp.center leftOp.radius →
      leftOp.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T))
    (x : ℕ → Space a)
    (hx : ∀ n, x n ∈ middleExpressionBase C δ M hδ hM T reference leftOp Q)
    (hc : Tendsto (fun n => controlArguments C (x n) T) atTop (𝓝 (controlCenter δ M)))
    (hright : Tendsto (fun n => segmentPoint C (x n) 0
      (additiveBActionLength C (x n) - T) T) atTop (𝓝 rightOp.center)) :
    ∀ᶠ n in atTop, x n ∈ composedTransferBase C δ M hδ hM T reference leftOp rightOp Q := by
  let f := middleArgumentExpressions C δ M hδ hM T reference leftOp
  have hs := segmentFreeExpressions_eventually_regular C δ M hδ hM T 0 2 (.constant 0)
    x (fun n => (hx n).1.1.1.1) hc (Eventually.of_forall fun _ => trivial)
  filter_upwards [hs, hright.eventually (Metric.ball_mem_nhds _ rightOp.radius_positive)] with n hs hr
  have hy := middleExpressionBase_arguments C δ M hδ hM T reference leftOp Q hT hleftId (hx n)
  have had := (hx n).2
  have heval := rightArgumentExpressions_eval C δ M hδ hM T reference Q workingRoom
    (hx n).1.1.1.1 hT (hx n).1.1.1.2.le hy had
  change (fun k => (rightArgumentExpressions C δ M hδ hM T reference Q k).eval
    (terminalGraphLift f (x n))) = _ at heval
  refine ⟨hx n, ?_, ?_⟩
  · apply segmentComposedExpressions_regular
    · simpa only [terminalGraphLift, Fin.castAddEmb_apply, Fin.append_left] using hs
    · change (embeddedSegmentCall (a := a) Q).arguments (terminalGraphLift f (x n)) ∈
        Q.room.kernel.domain ∧ True
      refine ⟨?_, trivial⟩
      rwa [terminalGraphLift, embeddedSegmentCall_arguments]
  · change (fun k => (rightArgumentExpressions C δ M hδ hM T reference Q k).eval
      (terminalGraphLift f (x n))) ∈ _
    rwa [heval]

theorem composedTransfer_identity
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom) (hT : 0 ≤ T)
    (hleftId : ∀ y ∈ K.domain, ∀ u : ℝ, 0 ≤ u → u + T ≤ additiveBActionLength C y →
      segmentPoint C y 0 u T ∈ Metric.ball leftOp.center leftOp.radius →
      leftOp.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T))
    (hrightId : ∀ y ∈ K.domain, ∀ u : ℝ, 0 ≤ u → u + T ≤ additiveBActionLength C y →
      segmentPoint C y 0 u T ∈ Metric.ball rightOp.center rightOp.radius →
      rightOp.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T))
    {x : Space a} (hx : x ∈ composedTransferBase C δ M hδ hM T reference leftOp rightOp Q) :
    K.transfer x = (composedTransferExpression C δ M hδ hM T reference Q rightOp).eval
      (terminalGraphLift (middleArgumentExpressions C δ M hδ hM T reference leftOp) x) := by
  have hy := middleExpressionBase_arguments C δ M hδ hM T reference leftOp Q hT hleftId hx.1
  have heval := rightArgumentExpressions_eval C δ M hδ hM T reference Q workingRoom
    hx.1.1.1.1.1 hT hx.1.1.1.1.2.le hy hx.1.2
  change (fun k => (rightArgumentExpressions C δ M hδ hM T reference Q k).eval
    (terminalGraphLift (middleArgumentExpressions C δ M hδ hM T reference leftOp) x)) = _ at heval
  change K.transfer x = rightOp.value _
  rw [heval]
  have hball := hx.2.2
  rw [heval] at hball
  have hfit : 2 * T < additiveBActionLength C x := hx.1.1.1.1.2
  have hr := hrightId x hx.1.1.1.1.1 (additiveBActionLength C x - T)
    (by linarith only [hfit, hT]) (by linarith) hball
  have hend : additiveBActionLength C x - T + T = additiveBActionLength C x := by ring
  rw [hend, original_action_output C hx.1.1.1.1.1] at hr
  exact hr.symm

end Hilbert16.RawPackets.AdditiveBActionNormalization
