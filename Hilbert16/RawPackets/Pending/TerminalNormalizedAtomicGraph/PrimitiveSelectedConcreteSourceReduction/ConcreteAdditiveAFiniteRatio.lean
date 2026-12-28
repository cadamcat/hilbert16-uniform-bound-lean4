import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.DivergentKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOrdinaryResidualArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveALargeCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableGraphRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Complete finite-ratio additive action reductions from original inputs -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

/-- Original admitted large-clock additive data with finite clock ratio
produce one complete source-backed finite boundary reduction, retaining
all requested old independent jets and the SAME independent call chamber.
No source, ordinary limit or transfer identity is supplied by the caller.
Source: 10-terminal.tex:333–347,890–945,973–1029;
11-counting.tex:724–778,838–871. -/
theorem additiveA_finite_ratio_forwardPlan_source_reduction {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S)
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (ratio : ℝ) (hratio : Tendsto
      (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop (𝓝 ratio))
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence, R.rewriting.callCount = 1 ∧
      (∀ j, PrimitiveLibraryForwardPlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R)) := by
  obtain ⟨σ, hσ, center, b, B, Q, A, hQ, _, op, _, _, ⟨room⟩, _, _, hidentity, htail⟩ :=
    additiveA_action_forward_large_normalized_call C working sequence admitted large ratio hratio
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  have hbase (n : ℕ) : sequence (σ (n + N)) ∈ additiveAActionTransferOpenDomain C b B Q A op :=
    hN (n + N) (by omega)
  let W := additiveAActionKernelRewriting C b B Q A op hidentity words
  let z : ℕ → Space (a + W.extra) := fun n =>
    Fin.append (sequence (σ (n + N))) (W.graph.branch (sequence (σ (n + N))))
  have harg (n : ℕ) : (stableResidualGraphCall Q).arguments (z n) =
      additiveAActionOrdinaryResidualArguments C A op (sequence (σ (n + N))) := by
    change (stableResidualGraphCall Q).arguments (Fin.append (sequence (σ (n + N)))
      (terminalExplicitBranch (additiveAActionResidualExpressions C A op) (sequence (σ (n + N))))) = _
    exact additiveAActionGraphCall_arguments C b B Q A op (sequence (σ (n + N)))
  have hclock : Tendsto (fun n => additiveAActionOrdinaryResidualArguments C A op (sequence (σ n))
      (0 : Fin (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1))) atTop atTop := room.regime
  let k : Fin (a + W.extra) :=
    (0 : Fin (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1)).natAdd a
  have hcoord (n : ℕ) : z n k =
      additiveAActionOrdinaryResidualArguments C A op (sequence (σ (n + N))) 0 := by
    change (stableResidualGraphCall Q).arguments (z n)
      (0 : Fin (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1)) = _
    exact congrFun (harg n) (0 : Fin (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1))
  have hdiv : Tendsto (fun n => |z n k|) atTop atTop :=
    (tendsto_abs_atTop_atTop.comp (hclock.comp (tendsto_add_atTop_nat N))).congr'
      (Eventually.of_forall fun n => congrArg abs (hcoord n).symm)
  let R : KernelBoundaryReduction K words sequence := {
    subsequence := fun n => σ (n + N)
    strictMono := fun i j hij => hσ (Nat.add_lt_add_right hij N)
    rewriting := W
    admissible := hbase
    alternative := Or.inr ⟨{ coordinate := k, diverges := hdiv }⟩ }
  let newRoom := stableResidualGraphCallRoom Q z
    (fun n => additiveAActionOrdinaryResidualArguments C A op (sequence (σ n)))
    room (fun n => n + N) (tendsto_add_atTop_nat N) harg
  refine ⟨R, rfl, ?_, ?_⟩
  · intro j
    exact hQ
  · intro j
    change Nonempty (TerminalCallSequenceRegime (stableResidualGraphCall Q) z)
    exact ⟨.large newRoom⟩

theorem additiveA_finite_ratio_concretePlan_source_reduction {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S)
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (ratio : ℝ) (hratio : Tendsto
      (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop (𝓝 ratio))
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence, R.rewriting.callCount = 1 ∧
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R)) := by
  obtain ⟨R, hcount, hplan, hregime⟩ :=
    additiveA_finite_ratio_forwardPlan_source_reduction C working sequence admitted large ratio hratio words
  exact ⟨R, hcount, fun j => (hplan j).concretePlans, hregime⟩

#print axioms additiveA_finite_ratio_forwardPlan_source_reduction

end Hilbert16.RawPackets
