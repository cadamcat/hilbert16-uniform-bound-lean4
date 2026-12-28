import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedFastSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedResidualExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedResidualTransfer
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.TerminalModels.StableCoordinates
/-! # Exact finite mixed jets on the original open argument domain -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

def mixedDampedResidualPrebase {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (A : ℝ)
    (op : BoundedAnalyticOperation (mixedDampedParameterCount S + 1 + 1)) : Set (Space a) :=
  (K.domain ∩ {x | A < (C.layout x).2.1}) ∩
    {x | (TerminalExpression.analytic _ op (mixedDampedInverseClockExpressions C) :
      CallFreeTerminalExpression a).RegularAt x}

theorem mixedDampedResidualPrebase_open {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (A : ℝ)
    (op : BoundedAnalyticOperation (mixedDampedParameterCount S + 1 + 1)) :
    IsOpen (mixedDampedResidualPrebase C A op) :=
  (K.domain_open.inter (isOpen_lt continuous_const C.layout.continuous.snd.fst)).inter
    (terminalExpression_regular_open _)

theorem mixedDampedResidualPrebase_inverse_admitted {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (A : ℝ)
    (op : BoundedAnalyticOperation (mixedDampedParameterCount S + 1 + 1)) (x : Space a)
    (hx : x ∈ mixedDampedResidualPrebase C A op) :
    mixedDampedFastArguments C x ∈ Metric.ball op.center op.radius := by
  have h := hx.2.2
  rwa [mixedDampedInverseClockExpressions_eval C x hx.1.1] at h

theorem mixedDampedResidualPrebase_regular {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (A : ℝ)
    (op : BoundedAnalyticOperation (mixedDampedParameterCount S + 1 + 1)) (x : Space a)
    (hx : x ∈ mixedDampedResidualPrebase C A op) :
    ∀ j, (mixedDampedResidualArgumentExpressions C A op j).RegularAt x :=
  mixedDampedResidualArgumentExpressions_regular C A op x hx.1.1
    (((C.admitted x).mp hx.1.1).2.1).ne'
    (mixedDampedResidualPrebase_inverse_admitted C A op x hx)

def mixedDampedResidualRewriteBase {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) {center : Space (mixedDampedParameterCount S)} {b : MixedDampedSlowField S center}
    {B : StableResidualField b.spec b.spec.parameterCenter} (Q : StableResidualSource B) (A : ℝ)
    (op : BoundedAnalyticOperation (mixedDampedParameterCount S + 1 + 1)) : Set (Space a) :=
  mixedDampedResidualPrebase C A op ∩
    (terminalExplicitBranch (mixedDampedResidualArgumentExpressions C A op)) ⁻¹' Q.room.kernel.domain

theorem mixedDampedResidualRewriteBase_open {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) {center : Space (mixedDampedParameterCount S)} {b : MixedDampedSlowField S center}
    {B : StableResidualField b.spec b.spec.parameterCenter} (Q : StableResidualSource B) (A : ℝ)
    (op : BoundedAnalyticOperation (mixedDampedParameterCount S + 1 + 1)) :
    IsOpen (mixedDampedResidualRewriteBase C Q A op) := by
  have hc : ContinuousOn (terminalExplicitBranch (mixedDampedResidualArgumentExpressions C A op))
      (mixedDampedResidualPrebase C A op) := by
    intro x hx
    exact (AnalyticAt.pi fun j =>
      Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval
        (mixedDampedResidualArgumentExpressions C A op j)
        (mixedDampedResidualPrebase_regular C A op x hx j)).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage (mixedDampedResidualPrebase_open C A op) Q.room.kernel.domain_open

theorem mixedDampedResidualRewriteBase_arguments {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) {center : Space (mixedDampedParameterCount S)} {b : MixedDampedSlowField S center}
    {B : StableResidualField b.spec b.spec.parameterCenter} (Q : StableResidualSource B) (A : ℝ)
    (op : BoundedAnalyticOperation (mixedDampedParameterCount S + 1 + 1))
    (hidentity : ∀ x ∈ K.domain, A ≤ (C.layout x).2.1 →
      mixedDampedFastArguments C x ∈ Metric.ball op.center op.radius →
      op.value (mixedDampedFastArguments C x) = K.solution x (A / (C.layout x).2.1))
    (x : Space a) (hx : x ∈ mixedDampedResidualRewriteBase C Q A op) :
    terminalExplicitBranch (mixedDampedResidualArgumentExpressions C A op) x =
      mixedDampedResidualArguments C A x := by
  rw [mixedDampedResidualArgumentExpressions_eval C A op x hx.1.1.1, hidentity x hx.1.1.1 hx.1.1.2.le
    (mixedDampedResidualPrebase_inverse_admitted C A op x hx.1)]
  rfl

/-- The old mixed transfer and any finite set of its original independent
jets are rewritten on one explicit regular graph. The new primitive uses
its independent source-backed domain before the clock/shift ties are imposed.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
def mixedDampedResidualKernelRewriting {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (hdamp : S.damped = true) {center : Space (mixedDampedParameterCount S)}
    (b : MixedDampedSlowField S center) (B : StableResidualField b.spec b.spec.parameterCenter)
    (Q : StableResidualSource B) (A : ℝ) (hA : 0 ≤ A)
    (op : BoundedAnalyticOperation (mixedDampedParameterCount S + 1 + 1))
    (hidentity : ∀ x ∈ K.domain, A ≤ (C.layout x).2.1 →
      mixedDampedFastArguments C x ∈ Metric.ball op.center op.radius →
      op.value (mixedDampedFastArguments C x) = K.solution x (A / (C.layout x).2.1))
    (words : Finset (List (Fin a))) : KernelJetRewriting K words := by
  let f := mixedDampedResidualArgumentExpressions C A op
  let P : Fin 1 → PrimitiveCall (a + ((mixedDampedParameterCount S + 1) + 1 + 1)) :=
    fun _ => stableResidualGraphCall Q
  have hc : ∀ x ∈ mixedDampedResidualRewriteBase C Q A op, ∀ j,
      (P j).arguments (terminalGraphLift f x) ∈ (P j).primitive.kernel.domain := by
    intro x hx j
    change (stableResidualGraphCall Q).arguments (Fin.append x (terminalExplicitBranch f x)) ∈ _
    rw [stableResidualGraphCall_arguments]
    exact hx.2
  refine terminalExplicitKernelJetRewriting K words (mixedDampedResidualRewriteBase C Q A op)
    (mixedDampedResidualRewriteBase_open C Q A op) (fun x hx => hx.1.1.1) f
    (fun x hx => mixedDampedResidualPrebase_regular C A op x hx.1) P hc (.primitive 0 [])
    (fun x hx => hc x hx 0) ?_
  intro x hx
  have harg := mixedDampedResidualRewriteBase_arguments C Q A op hidentity x hx
  have hy : mixedDampedResidualArguments C A x ∈ Q.room.kernel.domain := by
    rw [← harg]
    exact hx.2
  change K.transfer x = Q.room.kernel.transfer
    ((stableResidualGraphCall Q).arguments (Fin.append x (terminalExplicitBranch f x)))
  rw [stableResidualGraphCall_arguments]
  change K.transfer x = Q.room.kernel.transfer
    (terminalExplicitBranch (mixedDampedResidualArgumentExpressions C A op) x)
  calc K.transfer x = Q.room.kernel.transfer (mixedDampedResidualArguments C A x) :=
      (mixed_damped_residual_transfer_identity C hdamp b B Q A hA x hx.1.1.1 hx.1.1.2.le hy).symm
    _ = Q.room.kernel.transfer
        (terminalExplicitBranch (mixedDampedResidualArgumentExpressions C A op) x) :=
      congrArg Q.room.kernel.transfer harg.symm

end Hilbert16.RawPackets
