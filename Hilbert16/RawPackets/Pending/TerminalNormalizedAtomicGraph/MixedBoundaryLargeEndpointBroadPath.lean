import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointBroadPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # Original paths in both broad normalized endpoint charts -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}

/-- Every old independent admitted input supplies the exact normalized
endpoint equation and broad profile, parameter and state bounds. The
reference chart supplies coordinates only.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem MixedBoundaryLargeSource.endpoint_broad_path (F : MixedBoundaryLargeSource D limit)
    (outer : Bool) {x : Space a} (hx : x ∈ K.domain) (hcut : F.shift x ≤ 1) :
    let y := F.actualEndpointArguments outer x
    let z := fun t => K.solution x (mixedEndpointTime (F.shift x) outer t)
    0 < (D.referenceCertificate.layout y).1 ∧ 0 ≤ (D.referenceCertificate.layout y).2.1 ∧
    ‖(D.referenceCertificate.layout y).2.2.1‖ < D.spec.profileRadius ∧
    ‖(D.referenceCertificate.layout y).2.2.2.1‖ < D.spec.profileRadius ∧
    ‖(D.referenceCertificate.layout y).2.2.2.2.2-D.spec.parameterCenter‖ < D.spec.parameterRadius ∧
    z 0 = (D.referenceCertificate.layout y).2.2.2.2.1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun u => z u-D.spec.stateCenter)
        (mixedFiniteField D.spec (D.referenceCertificate.layout y,t,z t-D.spec.stateCenter)) t) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, |z t-D.spec.stateCenter| < D.spec.stateRadius := by
  let z := fun t => K.solution x (mixedEndpointTime (F.shift x) outer t)
  let y := F.actualEndpointArguments outer x
  have hp := D.arguments_positive hx
  have hδ : 0 < F.shift x := add_pos (div_pos F.cut_positive hp.1) (div_pos F.cut_positive hp.2)
  have hb := F.endpoint_box outer hx ⟨hδ.le,hcut⟩ (z 0) |z 0-D.spec.stateCenter| le_rfl
  refine ⟨?_,hb.1.2.1.1,?_,?_,?_,?_,?_,?_⟩
  · change 0 < (D.referenceCertificate.layout (F.endpointArguments outer x (z 0))).1
    rw [F.endpoint_layout]
    exact mul_pos hp.1 hδ
  · exact (show ‖(D.referenceCertificate.layout y).2.2.1‖ ≤ C.amplitude by
      simpa only [y,z,MixedBoundaryLargeSource.actualEndpointArguments,mem_closedBall,dist_zero_right] using hb.1.2.2.1).trans_lt C.amplitude_small
  · exact (show ‖(D.referenceCertificate.layout y).2.2.2.1‖ ≤ C.amplitude by
      simpa only [y,z,MixedBoundaryLargeSource.actualEndpointArguments,mem_closedBall,dist_zero_right] using hb.1.2.2.2.1).trans_lt C.amplitude_small
  · exact (show ‖(D.referenceCertificate.layout y).2.2.2.2.2-D.spec.parameterCenter‖ ≤ C.parameterSlack by
      simpa only [y,z,MixedBoundaryLargeSource.actualEndpointArguments,mem_closedBall,dist_eq_norm] using hb.1.2.2.2.2.2).trans_lt C.parameterSlack_small
  · rw [MixedBoundaryLargeSource.actualEndpointArguments,F.endpoint_layout]
    rfl
  · intro t ht
    exact F.endpoint_derivative outer hx ⟨hδ.le,hcut⟩ _ t ht
  · intro t ht
    exact C.trajectory_room x hx _ (mixedEndpointTime_mem _ outer ⟨hδ.le,hcut⟩ t ht)

end Hilbert16.RawPackets
