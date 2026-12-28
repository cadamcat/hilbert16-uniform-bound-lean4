import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteWholeFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # The actual shifted source has whole-flow identities on one open old domain -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryFiniteSource D limit)

namespace MixedBoundaryFiniteSource

def commonDomain (A : ℝ) : Set (Space a) :=
  F.cutDomain A ∩ (F.arguments A) ⁻¹' F.source.room.kernel.domain

theorem commonDomain_open (A : ℝ) (hA : 0 < A) : IsOpen (F.commonDomain A) :=
  (F.arguments_analytic A hA).continuousOn.isOpen_inter_preimage
    (F.cutDomain_open A) F.source.room.kernel.domain_open

end MixedBoundaryFiniteSource
namespace MixedBoundaryFiniteCall

variable {F}

/-- Whole paths, reconstruction and transfer agree on a common open
old independent domain containing one actual selected sequence tail. -/
def WholeMiddle (B : MixedBoundaryFiniteCall F) : Prop :=
  IsOpen (F.commonDomain B.cut) ∧
  AnalyticOnNhd ℝ (F.arguments B.cut) (F.cutDomain B.cut) ∧
  (∀ᶠ n in atTop, sequence (F.index (B.subsequence n)) ∈ F.commonDomain B.cut) ∧
  ∀ x ∈ F.commonDomain B.cut,
    EqOn (F.source.room.kernel.solution (F.arguments B.cut x))
      (fun t => K.solution x (layerMiddleTime (F.shift B.cut x) t)-F.interior.center) (Icc (0 : ℝ) 1) ∧
    EqOn (fun t => F.source.room.kernel.solution (F.arguments B.cut x) t+F.interior.center)
      (fun t => K.solution x (layerMiddleTime (F.shift B.cut x) t)) (Icc (0 : ℝ) 1) ∧
    F.source.room.kernel.transfer (F.arguments B.cut x)+F.interior.center = K.solution x (1-F.shift B.cut x)

end MixedBoundaryFiniteCall

/-- Original paths identify the whole same-source middle flow and its
transfer on one OPEN old independent domain, before any state or jet ties.
The source, cut, actual input selection and independent chamber are retained.
Source: 10-terminal.tex:846–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_boundary_finite_actual_whole_middle (B : MixedBoundaryFiniteCall F)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop) : B.WholeMiddle := by
  refine ⟨F.commonDomain_open B.cut B.cut_positive,F.arguments_analytic B.cut B.cut_positive,?_,?_⟩
  · have hclock := (F.clock_large large).comp B.strictMono.tendsto_atTop
    filter_upwards [B.admitted,hclock.eventually (eventually_gt_atTop (2*B.cut))] with n hn hcut
    exact ⟨⟨admitted _,hcut⟩,hn⟩
  · intro x hx
    exact ⟨F.whole_flow B.cut B.cut_positive.le hx.1.1 hx.1.2.le hx.2,
      F.whole_reconstruction B.cut B.cut_positive.le hx.1.1 hx.1.2.le hx.2,
      F.middle_transfer B.cut B.cut_positive.le hx.1.1 hx.1.2.le hx.2⟩

end Hilbert16.RawPackets
