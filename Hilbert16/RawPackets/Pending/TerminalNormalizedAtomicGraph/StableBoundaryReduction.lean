import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.DivergentKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableFastTimeOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableGraphRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableLargeCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalModels.StableCoordinates
/-! # Divergent stable boundary reductions with retained actual sources -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

/-- The divergent stable branch constructs its actual finite boundary
reduction for every requested old word set. One tail retains the same
source-backed primitive, independent chamber and all exact old jets.
Source: 07-regular.tex:41–45,119–129; 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778,838–871. -/
theorem stable_large_clock_boundary_reduction {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (v : ℝ) (η : Space S.ordinaryDimension)
    (input_limit : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 v))
    (parameter_limit : Tendsto (fun n => (C.layout (sequence n)).2.2) atTop (𝓝 η))
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence, R.rewriting.callCount = 1 ∧
      (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R)) := by
  obtain ⟨b, Q, A, hA, op, hidentity, hargs, ⟨room⟩, htail⟩ :=
    stable_large_clock_normalized_call C sequence admitted large v η input_limit parameter_limit
  have hbaseTail : ∀ᶠ n in atTop, sequence n ∈ stableResidualRewriteBase C Q A op := by
    filter_upwards [htail, large.eventually (eventually_gt_atTop A)] with n hn hq
    have hqpos : 0 < (C.layout (sequence n)).1 :=
      C.threshold_positive.trans ((C.admitted _).mp (admitted n)).1
    have hpre : sequence n ∈ stableResidualPrebase C A op :=
      ⟨⟨admitted n, hq⟩, stableInverseClockExpressions_regular C _ hqpos.ne',
        by rw [stableInverseClockExpressions_eval]; exact hn.2.1⟩
    refine ⟨hpre, ?_⟩
    have heq : terminalExplicitBranch (stableResidualArgumentExpressions C A op) (sequence n) =
        stableResidualArguments C A (sequence n) := by
      rw [stableResidualArgumentExpressions_eval, hidentity _ (admitted n) hq.le hn.2.1]
      rfl
    change terminalExplicitBranch (stableResidualArgumentExpressions C A op) (sequence n) ∈
      Q.room.kernel.domain
    exact (congrArg (fun y : Space ((S.ordinaryDimension + 1) + 1 + 1) =>
      y ∈ Q.room.kernel.domain) heq).mpr hn.1
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbaseTail
  have hbase (n : ℕ) : sequence (n + N) ∈ stableResidualRewriteBase C Q A op :=
    hN (n + N) (by omega)
  let W := stableResidualKernelRewriting C b Q A hA.le op hidentity words
  let z : ℕ → Space (a + W.extra) := fun n =>
    Fin.append (sequence (n + N)) (W.graph.branch (sequence (n + N)))
  have harg (n : ℕ) : (stableResidualGraphCall Q).arguments (z n) =
      stableResidualArguments C A (sequence (n + N)) := by
    change (stableResidualGraphCall Q).arguments (Fin.append (sequence (n + N))
      (terminalExplicitBranch (stableResidualArgumentExpressions C A op) (sequence (n + N)))) = _
    rw [stableResidualGraphCall_arguments]
    exact stableResidualRewriteBase_arguments C Q A op hidentity _ (hbase n)
  have hclock : Tendsto (fun n => stableResidualArguments C A (sequence n)
      (0 : Fin ((S.ordinaryDimension + 1) + 1 + 1))) atTop atTop := room.regime
  let k : Fin (a + W.extra) := (0 : Fin ((S.ordinaryDimension + 1) + 1 + 1)).natAdd a
  have hcoord (n : ℕ) : z n k = stableResidualArguments C A (sequence (n + N)) 0 := by
    change (stableResidualGraphCall Q).arguments (z n)
      (0 : Fin ((S.ordinaryDimension + 1) + 1 + 1)) = _
    exact congrFun (harg n) (0 : Fin ((S.ordinaryDimension + 1) + 1 + 1))
  have hdiv : Tendsto (fun n => |z n k|) atTop atTop :=
    (tendsto_abs_atTop_atTop.comp (hclock.comp (tendsto_add_atTop_nat N))).congr'
      (Eventually.of_forall fun n => congrArg abs (hcoord n).symm)
  let R : KernelBoundaryReduction K words sequence := {
    subsequence := fun n => n + N
    strictMono := fun i j hij => Nat.add_lt_add_right hij N
    rewriting := W
    admissible := hbase
    alternative := Or.inr ⟨{ coordinate := k, diverges := hdiv }⟩ }
  let newRoom := stableResidualGraphCallRoom Q z (fun n => stableResidualArguments C A (sequence n))
    room (fun n => n + N) (tendsto_add_atTop_nat N) harg
  refine ⟨R, rfl, ?_, ?_⟩
  · intro j
    exact Q.sources
  · intro j
    change Nonempty (TerminalCallSequenceRegime (stableResidualGraphCall Q) z)
    exact ⟨.large newRoom⟩

end Hilbert16.RawPackets
