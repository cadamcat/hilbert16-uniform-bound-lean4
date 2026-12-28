import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionFastField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOrderedField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointParameterBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionClock
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionRealField
import Hilbert16.TerminalModels.StableRealField
/-! # Initial fast trajectories on the actual additive endpoint pieces -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAEndpointActionLength (A : ℝ) (right : Bool) (x : Space a) : ℝ :=
  additiveASegmentActionLength (C.layout x).1 (C.layout x).2.2.1
    (additiveAEndpointInner C A right x) (additiveAEndpointOuter C A right x)

def additiveAEndpointSlowParameters (A : ℝ) (right : Bool) (x : Space a) :=
  additiveAEndpointTupleSlow (additiveAEndpointTuple C A right x)

theorem additiveAEndpointActionLength_positive (A : ℝ) (hA : 1 < A) (right : Bool)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    0 < additiveAEndpointActionLength C A right x := by
  have h := additiveAAction_admitted C hx.1
  have hp := additiveAEndpoint_interval C A hA right hx
  exact (additiveASegmentAction_data _ _ _ _ h.1 h.2.1 hp.1 hp.2.1).2.2

set_option maxHeartbeats 1000000 in
/-- The fast flow for the full original field equals the actual endpoint
trajectory on the old independent domain, for either endpoint and either
orientation. Source: 10-terminal.tex:333–347,890–945,973–1029. -/
theorem additiveAEndpointFastFlow_original_identity
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (A : ℝ) (hA : 1 < A) (right : Bool) (D : ℝ) (hD : 0 ≤ D)
    (U : Set ((ℝ × Space (S.ordinaryDimension + S.slow.count + 2)) × ℝ))
    (Φ : ((ℝ × Space (S.ordinaryDimension + S.slow.count + 2)) × ℝ) × ℝ → ℝ)
    (initial : ∀ w ∈ U, Φ (w, 0) = w.2)
    (solution : ∀ w ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      (w.1, t, Φ (w, t)) ∈ additiveAActionFastDomain S D ∧
      HasDerivAt (fun s => Φ (w, s))
        (additiveAActionFastField S D (w.1, t, Φ (w, t))) t)
    (x : Space a) (hx : x ∈ additiveAMiddleCutDomain C A)
    (hDT : D ≤ additiveAEndpointActionLength C A right x)
    (hw : (((additiveAEndpointActionLength C A right x)⁻¹,
      additiveAEndpointSlowParameters C A right x), additiveAEndpointActionState C A right x 0) ∈ U) :
    Φ ((((additiveAEndpointActionLength C A right x)⁻¹,
      additiveAEndpointSlowParameters C A right x), additiveAEndpointActionState C A right x 0), 1) =
      additiveAEndpointActionState C A right x (D / additiveAEndpointActionLength C A right x) := by
  let T := additiveAEndpointActionLength C A right x
  let ξ := additiveAEndpointSlowParameters C A right x
  let v := additiveAEndpointActionState C A right x 0
  let w := ((T⁻¹, ξ), v)
  let z : ℝ → ℝ := fun t => additiveAEndpointActionState C A right x ((D / T) * t)
  have hT : 0 < T := additiveAEndpointActionLength_positive C A hA right hx
  have hp := additiveAEndpoint_interval C A hA right hx
  have hratio : 0 ≤ D / T ∧ D / T ≤ 1 :=
    ⟨div_nonneg hD hT.le, (div_le_one hT).mpr hDT⟩
  have htime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (D / T) * t ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg hratio.1 ht.1
    · nlinarith [ht.1, ht.2, hratio.1, hratio.2]
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt z (additiveAActionFastField S D (w.1, t, z t)) t := by
    have hscale : HasDerivAt (fun s : ℝ => (D / T) * s) (D / T) t := by
      simpa using (hasDerivAt_id t).const_mul (D / T)
    have hd := (additiveASegmentActionState_derivative C hx.1 _ _ hp.1 hp.2.1 hp.2.2
      (htime t ht)).comp t hscale
    have hroom := additiveAActionSlowDomain_of_independent S _ _ _ _ _ _ _
      (additiveASegmentActionIndependentDomain_original C working hx.1 _ _ hp.1 hp.2.1 hp.2.2
        (htime t ht))
    have hold : (w.1, t, z t) ∈ additiveAActionFastDomain S D := by
      simpa only [additiveAActionFastDomain, Set.mem_setOf_eq, additiveAActionFastArgument,
        w, ξ, z, additiveAEndpointSlowParameters, additiveAEndpointTupleSlow,
        additiveAEndpointTuple, additiveAEndpointActionState, div_eq_mul_inv] using hroom
    rw [additiveAActionFastField_real S D _ hold]
    let p := additiveAEndpointTuple C A right x
    have hf := additiveAActionIndependentField_forcing S p.2.2.2.1 p.2.1 p.1 p.2.2.2.2
      T ((D / T) * t) (z t)
    change HasDerivAt z ((-D * z t) + D * T⁻¹ * slowRealActionForcing _ _ _
      (stableSlowArgument ξ (D * T⁻¹ * t) (z t))) t
    convert hd using 1
    · rfl
    · change _ = additiveAActionIndependentField S
        (actionParameter p.2.2.2.1 p.2.1 p.1 p.2.2.2.2 T, (D / T) * t, fun _ => z t) 0 * (D / T)
      rw [hf]
      change _ = (-T * z t + slowRealActionForcing _ _ _
        (stableSlowArgument ξ ((D / T) * t) (z t))) * (D / T)
      rw [show D * T⁻¹ * t = (D / T) * t by rw [div_eq_mul_inv]]
      field_simp [hT.ne']
      <;> ring
  have heq : EqOn (fun t => Φ (w, t)) z (Icc (0 : ℝ) 1) := by
    apply Hilbert16.Flows.eqOn_Icc_of_analytic_right
      (Hilbert16.Flows.analyticOnNhd_slice (additiveAActionFastField_analytic S D) w.1)
    · exact HasDerivAt.continuousOn fun t ht => (solution w hw t ht).2
    · exact fun t ht => (solution w hw t ht).1
    · exact fun t ht => ((solution w hw t (Ico_subset_Icc_self ht)).2).hasDerivWithinAt
    · exact HasDerivAt.continuousOn hz
    · exact fun t ht => (hz t (Ico_subset_Icc_self ht)).hasDerivWithinAt
    · simpa only [z, mul_zero] using initial w hw
  simpa [z, w, T, ξ, v] using heq (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)

end Hilbert16.RawPackets
