import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointOriginalFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
/-! # Broad ordinary endpoint operations agree with the original trajectory -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint

/-- Uniqueness compares the ordinary operation with the actual old
endpoint path inside the broad analytic field domain. The reanchored
input need not belong to the old kernel's admitted input box.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem MixedFiniteFlowOperation.endpoint_identity
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
    (F : MixedFiniteFlowOperation C) (δ : ℝ) (left : Bool) (x : Space a)
    (hx : x ∈ K.domain) (hδ : δ ∈ Icc (0 : ℝ) 1)
    (harg : mixedEndpointArguments C δ left x (K.solution x (mixedEndpointTime δ left 0)) ∈
      ball F.operation.center (2*F.operation.radius)) :
    F.operation.value (mixedEndpointArguments C δ left x (K.solution x (mixedEndpointTime δ left 0))) =
      K.solution x (mixedEndpointTime δ left 1) := by
  let y := mixedEndpointArguments C δ left x (K.solution x (mixedEndpointTime δ left 0))
  obtain ⟨z,hz,hd,hroom,hvalue⟩ := F.solves y harg
  have hold := mixed_endpoint_original_derivative C δ left x hx hδ
    (K.solution x (mixedEndpointTime δ left 0))
  have hinit : z 0 = K.solution x (mixedEndpointTime δ left 0)-S.stateCenter := by
    rw [mixedEndpointArguments_layout] at hz
    exact hz
  have heq := Hilbert16.Flows.eqOn_Icc_of_analytic_right
    (Hilbert16.Flows.analyticOnNhd_slice (mixedFiniteField_analytic S) (C.layout y))
    (HasDerivAt.continuousOn hd) hroom
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (HasDerivAt.continuousOn hold)
    (fun t ht => (hold t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hinit
  have h := heq (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  dsimp only at h
  dsimp only [y] at hvalue
  linarith only [h,hvalue]

end Hilbert16.RawPackets
