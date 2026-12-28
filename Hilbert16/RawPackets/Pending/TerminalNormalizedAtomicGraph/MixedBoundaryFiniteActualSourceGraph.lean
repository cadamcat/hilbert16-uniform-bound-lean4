import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteActualComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteCompositionIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteEndpointClocks
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteWholeMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerGraphRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # One actual selected regular source graph retains its independent chamber and divergent clock -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryFiniteSource D limit}

namespace MixedBoundaryFiniteCall

def FiniteSourceGraph (B : MixedBoundaryFiniteCall F) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ O : Bool → MixedFiniteFlowOperation D.referenceCertificate,
    (∀ left,
      (D.referenceCertificate.layout (O left).operation.center).1 = B.cut*(F.normalization.scale : ℝ) ∧
      (D.referenceCertificate.layout (O left).operation.center).2.1 = 0 ∧
      Tendsto (fun n => F.actualEndpointArguments B.cut left
        (sequence (F.index (B.subsequence (σ n))))) atTop (𝓝 (O left).operation.center)) ∧
    Nonempty (LargeTerminalCallRoom (mixedIntegerGraphCall (a := a) F.source)
      (fun n => F.sourceGraphPoint B.cut O (sequence (F.index (B.subsequence (σ n)))))) ∧
    Tendsto (fun n => |F.sourceGraphPoint B.cut O (sequence (F.index (B.subsequence (σ n))))
      ((0 : Fin (MixedIntegerArity D.spec)).natAdd a)|) atTop atTop ∧
    (∀ word x, x ∈ F.finiteSourceDomain B.cut O →
      independentJet word (F.seriesTransfer B.cut O) x = independentJet word K.transfer x) ∧
    ∀ n, let x := sequence (F.index (B.subsequence (σ n)))
      x ∈ F.finiteSourceDomain B.cut O ∧
      F.sourceGraphPoint B.cut O x ∈ (F.sourceGraph B.cut O).ambient ∧
      (F.sourceGraph B.cut O).equation (F.sourceGraphPoint B.cut O x) = 0 ∧
      (mixedIntegerGraphCall (a := a) F.source).arguments (F.sourceGraphPoint B.cut O x) = F.arguments B.cut x ∧
      (mixedIntegerGraphCall (a := a) F.source).arguments (F.sourceGraphPoint B.cut O x) ∈ F.source.room.kernel.domain ∧
      F.sourceGraphPoint B.cut O x ((0 : Fin (MixedIntegerArity D.spec)).natAdd a) = F.clock x-2*B.cut

end MixedBoundaryFiniteCall

/-- Original finite shifted-clock data construct a common actual regular
source graph with its literal divergent clock, BOTH endpoint limits and the
SAME independent source chamber. No new source or admission service is needed.
Source: 10-terminal.tex:846–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_boundary_finite_actual_source_graph (B : MixedBoundaryFiniteCall F)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (full : B.FullComposition) : B.FiniteSourceGraph := by
  obtain ⟨σ,hσ,O,hop,hfirst,hlast,⟨room⟩,hopen,hanalytic,hidentity,hjets,htail⟩ := full
  have hsmall : ∀ᶠ n in atTop,
      |F.shift B.cut (sequence (F.index (B.subsequence (σ n))))*
        (D.arguments (sequence (F.index (B.subsequence (σ n))))).2.1| < 1 := by
    have h := ((F.endpoint_clock_limits large B.cut).2.comp B.strictMono.tendsto_atTop).comp hσ.tendsto_atTop
    have heq (n : ℕ) : F.shift B.cut (sequence (F.index (B.subsequence (σ n))))*
        (D.arguments (sequence (F.index (B.subsequence (σ n))))).2.1 =
        (D.arguments (sequence (F.index (B.subsequence (σ n))))).2.1*
          F.shift B.cut (sequence (F.index (B.subsequence (σ n)))) := mul_comm _ _
    exact (h.congr' (Eventually.of_forall fun n => (heq n).symm)).abs.eventually
      (Iio_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
  obtain ⟨start,hstart⟩ := eventually_atTop.mp hsmall
  let τ := fun n => σ (n+start)
  have hbase (n : ℕ) : sequence (F.index (B.subsequence (τ n))) ∈ F.finiteSourceDomain B.cut O :=
    ⟨(htail (n+start)).1,hstart (n+start) (by omega)⟩
  let z := fun n => F.sourceGraphPoint B.cut O (sequence (F.index (B.subsequence (τ n))))
  have harg (n : ℕ) : (mixedIntegerGraphCall (a := a) F.source).arguments (z n) =
      F.arguments B.cut (sequence (F.index (B.subsequence (σ (n+start))))) :=
    F.sourceGraph_arguments B.cut B.cut_positive.le O (hbase n)
  have hclock : Tendsto (fun n => F.clock (sequence (F.index (B.subsequence (τ n))))) atTop atTop :=
    (((F.clock_large large).comp B.strictMono.tendsto_atTop).comp hσ.tendsto_atTop).comp
      (tendsto_add_atTop_nat start)
  have hdiv : Tendsto (fun n => |z n ((0 : Fin (MixedIntegerArity D.spec)).natAdd a)|) atTop atTop := by
    have h : Tendsto (fun n => F.clock (sequence (F.index (B.subsequence (τ n))))-2*B.cut) atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(2*B.cut)) hclock
    exact (tendsto_abs_atTop_atTop.comp h).congr' (Eventually.of_forall fun n =>
      congrArg abs (F.sourceGraph_clock B.cut B.cut_positive.le O (hbase n)).symm)
  refine ⟨τ,fun _ _ h => hσ (Nat.add_lt_add_right h start),O,?_,?_,hdiv,?_,?_⟩
  · intro left
    exact ⟨(hop left).1,(hop left).2.1,(hop left).2.2.1.comp (tendsto_add_atTop_nat start)⟩
  · exact ⟨mixedIntegerGraphCallRoom F.source z
      (fun n => F.arguments B.cut (sequence (F.index (B.subsequence (σ n))))) room
        (fun n => n+start) (tendsto_add_atTop_nat start) harg⟩
  · intro word x hx
    exact F.series_old_jets B.cut B.cut_positive.le O word hx.1
  · intro n
    have ht := (F.sourceGraph B.cut O).tied _ (hbase n)
    exact ⟨hbase n,ht.1,ht.2,harg n,F.sourceGraph_call_admitted B.cut B.cut_positive.le O (hbase n),
      F.sourceGraph_clock B.cut B.cut_positive.le O (hbase n)⟩

end Hilbert16.RawPackets
