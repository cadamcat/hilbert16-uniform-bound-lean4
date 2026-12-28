import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
/-! # Ordinary flow comparison for an independent finite mixed path -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint

/-- A broad finite-field path can be compared with a restricted ordinary
operation without being the admitted solution of the old smaller kernel.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem MixedFiniteFlowOperation.path_restriction_identity
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
    (F : MixedFiniteFlowOperation C) (x : Space a) (δ : ℝ) (left : Bool)
    (hδ : δ ∈ Icc (0 : ℝ) 1) (z : ℝ → ℝ)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun u => z u-S.stateCenter) (mixedFiniteField S (C.layout x,t,z t-S.stateCenter)) t)
    (hb : mixedEndpointArguments C δ left x (z (mixedEndpointTime δ left 0)) ∈
      ball F.operation.center (2*F.operation.radius)) :
    F.operation.value (mixedEndpointArguments C δ left x (z (mixedEndpointTime δ left 0))) =
      z (mixedEndpointTime δ left 1) := by
  let y := mixedEndpointArguments C δ left x (z (mixedEndpointTime δ left 0))
  obtain ⟨w,hw,hdw,hroom,hvalue⟩ := F.solves y hb
  have hold (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u => z (mixedEndpointTime δ left u)-S.stateCenter)
        (mixedFiniteField S (C.layout y,t,z (mixedEndpointTime δ left t)-S.stateCenter)) t := by
    have h := (hd _ (mixedEndpointTime_mem δ left hδ t ht)).comp t
      (mixedEndpointTime_derivative δ left t)
    rw [mixedEndpointArguments_layout,mixedFiniteEndpoint_field]
    simpa only [Function.comp_def,mul_comm] using! h
  have hinit : w 0 = z (mixedEndpointTime δ left 0)-S.stateCenter := by
    rw [mixedEndpointArguments_layout] at hw
    exact hw
  have heq := Hilbert16.Flows.eqOn_Icc_of_analytic_right
    (Hilbert16.Flows.analyticOnNhd_slice (mixedFiniteField_analytic S) (C.layout y))
    (HasDerivAt.continuousOn hdw) hroom
    (fun t ht => (hdw t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (HasDerivAt.continuousOn hold)
    (fun t ht => (hold t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hinit
  have h := heq (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  change w 1 = z (mixedEndpointTime δ left 1)-S.stateCenter at h
  linarith only [h,hvalue]

end Hilbert16.RawPackets
