import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryActualNormalization
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteEndpointClocks
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # Broad original coefficient and working-state bounds for both shifted endpoints -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryFiniteSource D limit)

namespace MixedBoundaryFiniteSource

/-- All closed boxes use the old amplitude and coefficient bounds,
including the independent copies in the normalized endpoint tuples.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem endpoint_box (A : ℝ) (left : Bool) {x : Space a} (hx : x ∈ K.domain)
    (hδ : F.shift A x ∈ Icc (0 : ℝ) 1) (v β N : ℝ) (hv : |v-D.spec.stateCenter| ≤ β)
    (hW : (D.arguments x).2.1*F.shift A x ≤ N) :
    D.referenceCertificate.layout (F.endpointArguments A left x v) ∈
      mixedFiniteParameterBox D.spec (A*(F.normalization.scale : ℝ)) N C.amplitude β C.parameterSlack := by
  rw [F.endpoint_layout]
  have hb := D.reference_box hx
  let p : MixedFiniteParameters D.spec := ((D.arguments x).1,(D.arguments x).2.1,
    (D.arguments x).2.2.1,(D.arguments x).2.2.2.1,v,(D.arguments x).2.2.2.2.2)
  have hp : p ∈ mixedFiniteParameterBox D.spec (D.arguments x).1 (D.arguments x).2.1
      C.amplitude β C.parameterSlack := by
    refine ⟨⟨hb.1.1,hb.1.2.1,hb.1.2.2.1,hb.1.2.2.2.1,?_,hb.1.2.2.2.2.2⟩,hb.2.1,hb.2.2⟩
    simpa only [mem_closedBall,Real.dist_eq] using! hv
  exact mixedFiniteEndpointParameters_box hp (F.shift A x) hδ left v _ _ hv
    (F.endpoint_length A hx).le hW

/-- The same old working-state disk bounds both complete endpoint paths.
The fixed cut is retained and the transformed endpoint second clocks
converge to zero; no reference numerical input bound is used.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–789. -/
theorem actual_endpoint_boxes (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ β : ℝ, 0 < β ∧ β < D.spec.stateRadius ∧ ∀ᶠ n in atTop,
      let x := sequence (F.index n)
      F.shift A x ∈ Icc (0 : ℝ) 1 ∧ ∀ left : Bool,
        D.referenceCertificate.layout (F.actualEndpointArguments A left x) ∈
          mixedFiniteParameterBox D.spec (A*(F.normalization.scale : ℝ)) 1 C.amplitude β C.parameterSlack ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          |K.solution x (mixedEndpointTime (F.shift A x) left t)-D.spec.stateCenter| ≤ β := by
  obtain ⟨β,hβ,hβS,hw⟩ := D.working_paths working
  refine ⟨β,hβ,hβS,?_⟩
  filter_upwards [F.endpoint_shifts hA admitted large,
    (F.endpoint_clock_limits large A).2.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with n hn hW
  refine ⟨hn,fun left => ⟨?_,?_⟩⟩
  · exact F.endpoint_box A left (admitted _) hn _ β 1
      (hw _ (admitted _) _ (mixedEndpointTime_mem _ left hn 0 (by norm_num))).1 hW.le
  · intro t ht
    exact (hw _ (admitted _) _ (mixedEndpointTime_mem _ left hn t ht)).1

end MixedBoundaryFiniteSource
end Hilbert16.RawPackets
