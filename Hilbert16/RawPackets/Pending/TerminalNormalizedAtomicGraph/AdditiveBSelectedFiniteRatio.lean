import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalRatioSelection
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # The selected original additive ratio supplies the action-ratio reduction -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Original independent admission makes the inner clock nonzero, so a
finite limit of the actual clock ratio gives the exact finite action-ratio
limit on the same sequence. Source: 10-terminal.tex:517–555;
11-counting.tex:724–750. -/
theorem additiveB_selected_action_ratio_limit {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain) (r : ℝ)
    (hratio : Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1)
      atTop (𝓝 r)) :
    Tendsto (fun n => ((C.layout (sequence n)).2.1 - (C.layout (sequence n)).1) /
      (C.layout (sequence n)).1) atTop (𝓝 (r - 1)) := by
  have heq (n : ℕ) : ((C.layout (sequence n)).2.1 - (C.layout (sequence n)).1) /
      (C.layout (sequence n)).1 = (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1 - 1 := by
    have hq := (primitive_admitted_clock_bounds (.additiveB S C) (sequence n) (admitted n)).1
    change 0 < (C.layout (sequence n)).1 at hq
    rw [sub_div, div_self hq.ne']
  exact (hratio.sub_const 1).congr' (Eventually.of_forall fun n => (heq n).symm)

/-- The supplied finite-ratio construction is invoked on the actual old
certificate, state room, working room, sequence and words. The action-ratio
limit is derived from the selected original clock ratio, with no additional
source or chart premise. Source: 10-terminal.tex:517–555,890–945,973–1029;
11-counting.tex:724–778. -/
theorem additiveB_selected_finite_ratio_source_reduction
    (finiteRatio : AdditiveBFiniteRatioSourceReductionStatement)
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (stateRoom : UniformKernelStateRoom K)
    (working : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (r : ℝ) (hratio : Tendsto
      (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop (𝓝 r))
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R)) :=
  finiteRatio C stateRoom working words sequence admitted large (r - 1)
    (additiveB_selected_action_ratio_limit C sequence admitted r hratio)

end Hilbert16.RawPackets
