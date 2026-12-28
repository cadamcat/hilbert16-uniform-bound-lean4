import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionFastArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOrdinaryResidualArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionResidualExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableGraphRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
/-! # All original additive action jets on one explicit regular graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
variable {center : Space (S.ordinaryDimension + S.slow.count + 2)}
variable (b : AdditiveAActionStableField S center) (B : StableResidualField b.spec center)
variable (Q : StableResidualSource B)

theorem additiveAActionTransferOpenDomain_expressions_regular (A : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (x : Space a) (hx : x ∈ additiveAActionTransferOpenDomain C b B Q A op) :
    ∀ j, (additiveAActionResidualExpressions C A op j).RegularAt x := by
  have h := additiveAAction_admitted C hx.1.1.1
  exact additiveAActionResidualExpressions_regular C A op x h.1.ne' h.2.2.ne' hx.1.1.2

theorem additiveAActionGraphCall_arguments (A : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)) (x : Space a) :
    (stableResidualGraphCall Q).arguments
      (Fin.append x (terminalExplicitBranch (additiveAActionResidualExpressions C A op) x)) =
        additiveAActionOrdinaryResidualArguments C A op x :=
  (stableResidualGraphCall_arguments Q x _).trans (additiveAActionResidualExpressions_eval C A op x)

/-- The full old transfer identity produces every finite original
independent derivative on the SAME explicit regular graph. All coefficient,
ratio, shift and amplitude copies remain independent in the new primitive.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
def additiveAActionKernelRewriting (A : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (identity : ∀ x ∈ additiveAActionTransferOpenDomain C b B Q A op,
      K.transfer x = Q.room.kernel.transfer (additiveAActionOrdinaryResidualArguments C A op x))
    (words : Finset (List (Fin a))) : KernelJetRewriting K words := by
  let f := additiveAActionResidualExpressions C A op
  let P : Fin 1 → PrimitiveCall (a + (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1)) :=
    fun _ => stableResidualGraphCall Q
  have hc : ∀ x ∈ additiveAActionTransferOpenDomain C b B Q A op, ∀ j,
      (P j).arguments (terminalGraphLift f x) ∈ (P j).primitive.kernel.domain := by
    intro x hx j
    have harg := additiveAActionGraphCall_arguments C b B Q A op x
    exact (congrArg (fun y : Space (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1) =>
      y ∈ Q.room.kernel.domain) harg).mpr hx.2
  refine terminalExplicitKernelJetRewriting K words (additiveAActionTransferOpenDomain C b B Q A op)
    (additiveAActionTransferOpenDomain_open C b B Q A op) (fun x hx => hx.1.1.1)
    f (fun x hx => additiveAActionTransferOpenDomain_expressions_regular C b B Q A op x hx)
    P hc (.primitive 0 []) (fun x hx => hc x hx 0) ?_
  intro x hx
  change K.transfer x = Q.room.kernel.transfer
    ((stableResidualGraphCall Q).arguments (Fin.append x (terminalExplicitBranch f x)))
  exact (identity x hx).trans (congrArg Q.room.kernel.transfer
    (additiveAActionGraphCall_arguments C b B Q A op x).symm)

end Hilbert16.RawPackets
