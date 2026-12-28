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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableFastTimeOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualTransfer
import Hilbert16.TerminalModels.StableCoordinates
/-! # Exact finite stable jets on the original open argument domain -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

def stableResidualPrebase {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (A : ℝ)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + 1 + 1)) : Set (Space a) :=
  (K.domain ∩ {x | A < (C.layout x).1}) ∩
    {x | (TerminalExpression.analytic _ op (stableInverseClockExpressions C) :
      CallFreeTerminalExpression a).RegularAt x}

theorem stableResidualPrebase_open {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (A : ℝ)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + 1 + 1)) :
    IsOpen (stableResidualPrebase C A op) :=
  (K.domain_open.inter (isOpen_lt continuous_const C.layout.continuous.fst)).inter
    (terminalExpression_regular_open _)

theorem stableResidualPrebase_inverse_admitted {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (A : ℝ)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + 1 + 1)) (x : Space a)
    (hx : x ∈ stableResidualPrebase C A op) :
    stableInverseClockArguments C x ∈ Metric.ball op.center op.radius := by
  have h := hx.2.2
  rwa [stableInverseClockExpressions_eval] at h

theorem stableResidualPrebase_regular {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (A : ℝ)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + 1 + 1)) (x : Space a)
    (hx : x ∈ stableResidualPrebase C A op) :
    ∀ j, (stableResidualArgumentExpressions C A op j).RegularAt x :=
  stableResidualArgumentExpressions_regular C A op x
    (C.threshold_positive.trans ((C.admitted x).mp hx.1.1).1).ne'
    (stableResidualPrebase_inverse_admitted C A op x hx)

def stableResidualRewriteBase {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) {η : Space S.ordinaryDimension} {b : StableResidualField S η}
    (Q : StableResidualSource b) (A : ℝ)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + 1 + 1)) : Set (Space a) :=
  stableResidualPrebase C A op ∩
    (terminalExplicitBranch (stableResidualArgumentExpressions C A op)) ⁻¹' Q.room.kernel.domain

theorem stableResidualRewriteBase_open {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) {η : Space S.ordinaryDimension} {b : StableResidualField S η}
    (Q : StableResidualSource b) (A : ℝ)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + 1 + 1)) :
    IsOpen (stableResidualRewriteBase C Q A op) := by
  have hc : ContinuousOn (terminalExplicitBranch (stableResidualArgumentExpressions C A op))
      (stableResidualPrebase C A op) := by
    intro x hx
    exact (AnalyticAt.pi fun j =>
      Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval
        (stableResidualArgumentExpressions C A op j)
        (stableResidualPrebase_regular C A op x hx j)).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage (stableResidualPrebase_open C A op) Q.room.kernel.domain_open

def stableResidualGraphCall {a : ℕ} {S : StableSpec} {η : Space S.ordinaryDimension}
    {b : StableResidualField S η} (Q : StableResidualSource b) :
    PrimitiveCall (a + ((S.ordinaryDimension + 1) + 1 + 1)) where
  argumentCount := (S.ordinaryDimension + 1) + 1 + 1
  primitive := Q.primitive
  slot := Fin.natAddEmb a

theorem stableResidualGraphCall_arguments {a : ℕ} {S : StableSpec}
    {η : Space S.ordinaryDimension} {b : StableResidualField S η} (Q : StableResidualSource b)
    (x : Space a) (y : Space ((S.ordinaryDimension + 1) + 1 + 1)) :
    (stableResidualGraphCall Q).arguments (Fin.append x y) = y := by
  ext j
  exact Fin.append_right x y j

theorem stableResidualRewriteBase_arguments {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) {η : Space S.ordinaryDimension} {b : StableResidualField S η}
    (Q : StableResidualSource b) (A : ℝ)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + 1 + 1))
    (hidentity : ∀ x ∈ K.domain, A ≤ (C.layout x).1 →
      stableInverseClockArguments C x ∈ Metric.ball op.center op.radius →
      op.value (stableInverseClockArguments C x) = K.solution x (A / (C.layout x).1))
    (x : Space a) (hx : x ∈ stableResidualRewriteBase C Q A op) :
    terminalExplicitBranch (stableResidualArgumentExpressions C A op) x =
      stableResidualArguments C A x := by
  rw [stableResidualArgumentExpressions_eval, hidentity x hx.1.1.1 hx.1.1.2.le
    (stableResidualPrebase_inverse_admitted C A op x hx.1)]
  rfl

/-- The old stable transfer and any finite set of its original independent
jets are rewritten on one explicit regular graph. The new primitive uses
its independent source-backed domain before the clock/shift ties are imposed.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
def stableResidualKernelRewriting {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) {η : Space S.ordinaryDimension}
    (b : StableResidualField S η) (Q : StableResidualSource b) (A : ℝ) (hA : 0 ≤ A)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + 1 + 1))
    (hidentity : ∀ x ∈ K.domain, A ≤ (C.layout x).1 →
      stableInverseClockArguments C x ∈ Metric.ball op.center op.radius →
      op.value (stableInverseClockArguments C x) = K.solution x (A / (C.layout x).1))
    (words : Finset (List (Fin a))) : KernelJetRewriting K words := by
  let f := stableResidualArgumentExpressions C A op
  let P : Fin 1 → PrimitiveCall (a + ((S.ordinaryDimension + 1) + 1 + 1)) :=
    fun _ => stableResidualGraphCall Q
  have hc : ∀ x ∈ stableResidualRewriteBase C Q A op, ∀ j,
      (P j).arguments (terminalGraphLift f x) ∈ (P j).primitive.kernel.domain := by
    intro x hx j
    change (stableResidualGraphCall Q).arguments (Fin.append x (terminalExplicitBranch f x)) ∈ _
    rw [stableResidualGraphCall_arguments]
    exact hx.2
  refine terminalExplicitKernelJetRewriting K words (stableResidualRewriteBase C Q A op)
    (stableResidualRewriteBase_open C Q A op) (fun x hx => hx.1.1.1) f
    (fun x hx => stableResidualPrebase_regular C A op x hx.1) P hc (.primitive 0 [])
    (fun x hx => hc x hx 0) ?_
  intro x hx
  have harg := stableResidualRewriteBase_arguments C Q A op hidentity x hx
  have hy : stableResidualArguments C A x ∈ Q.room.kernel.domain := by
    rw [← harg]
    exact hx.2
  change K.transfer x = Q.room.kernel.transfer
    ((stableResidualGraphCall Q).arguments (Fin.append x (terminalExplicitBranch f x)))
  rw [stableResidualGraphCall_arguments]
  change K.transfer x = Q.room.kernel.transfer
    (terminalExplicitBranch (stableResidualArgumentExpressions C A op) x)
  calc K.transfer x = Q.room.kernel.transfer (stableResidualArguments C A x) :=
      (stable_residual_transfer_identity C b Q A hA x hx.1.1.1 hx.1.1.2.le hy).symm
    _ = Q.room.kernel.transfer
        (terminalExplicitBranch (stableResidualArgumentExpressions C A op) x) :=
      congrArg Q.room.kernel.transfer harg.symm

end Hilbert16.RawPackets
