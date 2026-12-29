import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcretePackedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAOneCall
/-! # The packed middle call and its kernel reduction

The earlier call is the flattened residual call after both extensions.
The finite packed family appends the middle call and extends once. That
plan is the one the kernel reduction reads.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871;
04-calculus.tex:95–158.
-/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {S0 : StableSpec} {η : Space S0.ordinaryDimension}
  {field : StableResidualField S0 η}

theorem middlePacked_concrete (Qe : StableResidualSource field)
    (hQe : PrimitiveLibraryConcretePlanSources Qe.library)
    {S : AdditiveASpec} (Q : AdditiveAMiddleSource S)
    (hQ : PrimitiveLibraryConcretePlanSources Q.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (finitePackedCalls (middleResidualCall (a := a) Qe) Q.call j).primitive.library :=
  finite_branch_packed_plan (middleResidualCall (a := a) Qe) Q.call
    (middleResidualCall_concrete Qe hQe) (concretePlan_middleCall Q hQ)

variable {K : ScalarKernel a} {S : AdditiveASpec}

end Hilbert16.RawPackets
