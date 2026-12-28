import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.DivergentKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointCompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointCompositionIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerActualCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerActualComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerGraphRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerGraphRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSmallExponential
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripOperation
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Complete bounded-second-clock mixed reductions from the actual source -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {N : MixedChargeNormalization S} {sequence : ℕ → Space a}
  {ξ : Space (mixedBoundedWParameterCount S)}

theorem mixed_integer_actual_cut_clock_product_tendsto (V : MixedIntegerActualCall C N sequence ξ) :
    Tendsto (fun n => (V.cut/N.clock (C.layout (sequence n)).1)*(C.layout (sequence n)).2.1)
      atTop (𝓝 0) := by
  have hδ : Tendsto (fun n => V.cut/N.clock (C.layout (sequence n)).1) atTop (𝓝 0) := by
    simpa only [mixedIntegerParameter,Fin.cons_zero] using (tendsto_pi_nhds.mp V.ordinary_converges) 0
  let j : Fin (mixedBoundedWParameterCount S) := (0 : Fin 1).castAdd _
  have hW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 (ξ j)) := by
    simpa only [mixedIntegerParameter,Fin.cons_succ,mixedBoundedWParameters,mixedBoundedWParameter,
      j,Fin.append_left] using (tendsto_pi_nhds.mp V.ordinary_converges) j.succ
  simpa only [zero_mul] using hδ.mul hW

/-- The actual full composition constructs one finite regular graph and
all requested old jets, with the residual clock as a divergent graph
coordinate and the SAME independent source room/library on that graph.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_integer_actual_boundary_reduction (V : MixedIntegerActualCall C N sequence ξ)
    (full : V.FullComposition) (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence, R.rewriting.callCount = 1 ∧
      (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R)) := by
  obtain ⟨σ,hσ,op,hreal,hcent,hl,hr,⟨room⟩,hopen,ha,hb,hc,hd,he,htail,hid,hjet⟩ := full
  let identity := fun x (hx : x ∈ mixedIntegerCompositeDomain C N V.fieldRoom V.source V.cut op) =>
    (hid x hx).2.2.2.2
  let rewriting := mixedIntegerKernelRewriting C N V.fieldRoom V.source V.cut op identity words
  have hproduct := (mixed_integer_actual_cut_clock_product_tendsto V).comp hσ.tendsto_atTop
  have hsmall : ∀ᶠ n in atTop,
      |(V.cut/N.clock (C.layout (sequence (σ n))).1)*(C.layout (sequence (σ n))).2.1| < 1 :=
    hproduct.abs.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
  have hfinite : ∀ᶠ n in atTop, sequence (σ n) ∈ mixedIntegerFiniteDomain C N V.fieldRoom V.source V.cut op := by
    filter_upwards [htail,hsmall] with n hn hs
    have hL := ((C.admitted _).mp hn.1.1.1.1).1
    exact ⟨hn,terminalSmallExp_regular _ _ _
      (mixedCutClockProductExpression_regular C N V.cut _ (N.clock_positive hL).ne')
      (by rwa [mixedCutClockProductExpression_eval])⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp hfinite
  have hbase (n : ℕ) : sequence (σ (n+M)) ∈ mixedIntegerFiniteDomain C N V.fieldRoom V.source V.cut op :=
    hM (n+M) (by omega)
  let z : ℕ → Space (a+rewriting.extra) := fun n =>
    Fin.append (sequence (σ (n+M))) (rewriting.graph.branch (sequence (σ (n+M))))
  have harg (n : ℕ) : (mixedIntegerGraphCall (a := a) V.source).arguments (z n) =
      mixedIntegerCompositeArguments C N V.fieldRoom V.cut (op true) (sequence (σ (n+M))) := by
    change (mixedIntegerGraphCall V.source).arguments (Fin.append (sequence (σ (n+M)))
      (terminalExplicitBranch (mixedIntegerSourceExpressions C N V.center V.cut (op true))
        (sequence (σ (n+M))))) = _
    rw [mixedIntegerGraphCall_arguments]
    exact mixedIntegerSourceExpressions_eval C N V.fieldRoom V.cut (op true) _
      (((C.admitted _).mp (hbase n).1.1.1.1.1).1.ne')
  have hclock : Tendsto (fun n => mixedIntegerCompositeArguments C N V.fieldRoom V.cut (op true)
      (sequence (σ n)) (0 : Fin (MixedIntegerArity S))) atTop atTop := room.regime
  let k : Fin (a+rewriting.extra) := (0 : Fin (MixedIntegerArity S)).natAdd a
  have hcoord (n : ℕ) : z n k = mixedIntegerCompositeArguments C N V.fieldRoom V.cut (op true)
      (sequence (σ (n+M))) 0 := by
    change (mixedIntegerGraphCall V.source).arguments (z n) (0 : Fin (MixedIntegerArity S)) = _
    exact congrFun (harg n) (0 : Fin (MixedIntegerArity S))
  have hdiv : Tendsto (fun n => |z n k|) atTop atTop :=
    (tendsto_abs_atTop_atTop.comp (hclock.comp (tendsto_add_atTop_nat M))).congr'
      (Eventually.of_forall fun n => congrArg abs (hcoord n).symm)
  let reduction : KernelBoundaryReduction K words sequence := {
    subsequence := fun n => σ (n+M)
    strictMono := fun i j hij => hσ (Nat.add_lt_add_right hij M)
    rewriting := rewriting
    admissible := hbase
    alternative := Or.inr ⟨{ coordinate := k,diverges := hdiv }⟩ }
  let graphRoom := mixedIntegerGraphCallRoom V.source z
    (fun n => mixedIntegerCompositeArguments C N V.fieldRoom V.cut (op true) (sequence (σ n)))
    room (fun n => n+M) (tendsto_add_atTop_nat M) harg
  refine ⟨reduction,rfl,?_,?_⟩
  · intro j
    exact V.source.sources
  · intro j
    change Nonempty (TerminalCallSequenceRegime (mixedIntegerGraphCall V.source) z)
    exact ⟨.large graphRoom⟩

end Hilbert16.RawPackets
