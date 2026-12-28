import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointExtendedBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointOriginalFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesIdentity
/-! # Original endpoint paths retain broad independent finite-field bounds -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint

/-- Every old admitted trajectory supplies the broad reference-path
hypotheses for either reanchored endpoint, with no admission condition
on that endpoint's new incoming state.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_endpoint_broad_path
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    (δ : ℝ) (left : Bool) (x : Space a) (hx : x ∈ K.domain)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let y := mixedEndpointArguments C δ left x (K.solution x (mixedEndpointTime δ left 0))
    let z := fun t => K.solution x (mixedEndpointTime δ left t)
    0 < (C.layout y).1 ∧ 0 ≤ (C.layout y).2.1 ∧
    ‖(C.layout y).2.2.1‖ < S.profileRadius ∧ ‖(C.layout y).2.2.2.1‖ < S.profileRadius ∧
    ‖(C.layout y).2.2.2.2.2-S.parameterCenter‖ < S.parameterRadius ∧
    z 0 = (C.layout y).2.2.2.2.1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun u => z u-S.stateCenter) (mixedFiniteField S (C.layout y,t,z t-S.stateCenter)) t) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, |z t-S.stateCenter| < S.stateRadius := by
  let z := fun t => K.solution x (mixedEndpointTime δ left t)
  let y := mixedEndpointArguments C δ left x (z 0)
  have hb := mixed_endpoint_extended_box_mem C δ left x hx ⟨hδ.le,hδ₁⟩ (z 0)
    |z 0-S.stateCenter| ((C.layout x).1*δ) ((C.layout x).2.1*δ) le_rfl le_rfl le_rfl
  have hp := (C.admitted x).mp hx
  refine ⟨?_,hb.1.2.1.1,?_,?_,?_,?_,?_,?_⟩
  · change 0 < (C.layout (mixedEndpointArguments C δ left x (z 0))).1
    rw [mixedEndpointArguments_layout]
    exact mul_pos hp.1 hδ
  · exact (show ‖(C.layout y).2.2.1‖ ≤ C.amplitude by
      simpa only [mem_closedBall,dist_zero_right] using hb.1.2.2.1).trans_lt C.amplitude_small
  · exact (show ‖(C.layout y).2.2.2.1‖ ≤ C.amplitude by
      simpa only [mem_closedBall,dist_zero_right] using hb.1.2.2.2.1).trans_lt C.amplitude_small
  · exact (show ‖(C.layout y).2.2.2.2.2-S.parameterCenter‖ ≤ C.parameterSlack by
      simpa only [mem_closedBall,dist_eq_norm] using hb.1.2.2.2.2.2).trans_lt C.parameterSlack_small
  · rw [mixedEndpointArguments_layout]
    rfl
  · intro t ht
    exact mixed_endpoint_original_derivative C δ left x hx ⟨hδ.le,hδ₁⟩ _ t ht
  · intro t ht
    exact C.trajectory_room x hx _ (mixedEndpointTime_mem δ left ⟨hδ.le,hδ₁⟩ t ht)

end Hilbert16.RawPackets
