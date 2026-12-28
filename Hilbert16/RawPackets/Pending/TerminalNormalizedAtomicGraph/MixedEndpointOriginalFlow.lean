import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteTrajectory
/-! # Original trajectories on the same mixed endpoint kernels -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

/-- Restrict the actual original solution to an endpoint interval.
Its derivative is the original endpoint kernel's exact independent
generator, by division-free affine reanchoring.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem mixed_endpoint_original_derivative (δ : ℝ) (left : Bool) (x : Space a)
    (hx : x ∈ K.domain) (hδ : δ ∈ Icc (0 : ℝ) 1) (v t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u => K.solution x (mixedEndpointTime δ left u)-S.stateCenter)
      (mixedFiniteField S (C.layout (mixedEndpointArguments C δ left x v),t,
        K.solution x (mixedEndpointTime δ left t)-S.stateCenter)) t := by
  have hd := (mixedFiniteField_original_derivative C x hx _ (mixedEndpointTime_mem δ left hδ t ht)).comp t
    (mixedEndpointTime_derivative δ left t)
  rw [mixedEndpointArguments_layout,mixedFiniteEndpoint_field]
  simpa only [Function.comp_def,mul_comm] using! hd

theorem mixed_endpoint_original_domain (δ : ℝ) (left : Bool) (x : Space a)
    (hx : x ∈ K.domain) (hδ : δ ∈ Icc (0 : ℝ) 1) (v t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (C.layout (mixedEndpointArguments C δ left x v),t,
      K.solution x (mixedEndpointTime δ left t)-S.stateCenter) ∈ mixedFiniteDomain S := by
  have htime := mixedEndpointTime_mem δ left hδ t ht
  rw [mixedEndpointArguments_layout]
  change complexify (mixedFiniteArgument S _) ∈ S.field.domain
  rw [mixedFiniteEndpoint_argument]
  exact mixedFiniteField_original_domain C x hx _ _ htime (C.trajectory_room x hx _ htime)

/-- The same old mixed kernel, evaluated at its reanchored endpoint
arguments and actual initial state, equals the whole original endpoint
trajectory. Uniqueness uses the broad original analytic state domain.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem mixed_endpoint_flow_identity (δ : ℝ) (left : Bool) (x : Space a)
    (hx : x ∈ K.domain) (hδ : δ ∈ Icc (0 : ℝ) 1)
    (hnew : mixedEndpointArguments C δ left x
      (K.solution x (mixedEndpointTime δ left 0)) ∈ K.domain) :
    EqOn (K.solution (mixedEndpointArguments C δ left x
      (K.solution x (mixedEndpointTime δ left 0))))
      (fun t => K.solution x (mixedEndpointTime δ left t)) (Icc (0 : ℝ) 1) := by
  let y := mixedEndpointArguments C δ left x (K.solution x (mixedEndpointTime δ left 0))
  have hnewder := mixedFiniteField_original_derivative C y hnew
  have holdder := mixed_endpoint_original_derivative C δ left x hx hδ
    (K.solution x (mixedEndpointTime δ left 0))
  have hinit : K.solution y 0 = K.solution x (mixedEndpointTime δ left 0) :=
    mixedEndpointArguments_initial C δ left x _ hnew
  have heq := Hilbert16.Flows.eqOn_Icc_of_analytic_right
    (Hilbert16.Flows.analyticOnNhd_slice (mixedFiniteField_analytic S) (C.layout y))
    (HasDerivAt.continuousOn hnewder)
    (fun t ht => mixedFiniteField_original_domain C y hnew t _ ht (C.trajectory_room y hnew t ht))
    (fun t ht => (hnewder t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (HasDerivAt.continuousOn holdder)
    (fun t ht => (holdder t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (congrArg (fun z => z-S.stateCenter) hinit)
  intro t ht
  have h := heq ht
  dsimp only at h
  linarith only [h]

theorem mixed_endpoint_transfer_identity (δ : ℝ) (left : Bool) (x : Space a)
    (hx : x ∈ K.domain) (hδ : δ ∈ Icc (0 : ℝ) 1)
    (hnew : mixedEndpointArguments C δ left x
      (K.solution x (mixedEndpointTime δ left 0)) ∈ K.domain) :
    K.transfer (mixedEndpointArguments C δ left x (K.solution x (mixedEndpointTime δ left 0))) =
      K.solution x (mixedEndpointTime δ left 1) :=
  (K.transfer_identity _ hnew).trans
    (mixed_endpoint_flow_identity C δ left x hx hδ hnew (by norm_num : (1 : ℝ) ∈ Icc 0 1))

end Hilbert16.RawPackets
