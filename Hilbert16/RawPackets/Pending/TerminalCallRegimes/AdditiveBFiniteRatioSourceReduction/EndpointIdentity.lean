import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointField
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalAnnuli.LayerCoordinates
/-! # Original endpoint states from independent analytic flows

Uniqueness identifies the analytic endpoint transfer on the original open
independent domain before any graph substitution.
Source: 10-terminal.tex:890–945,973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli

def endpointParameters (S : AdditiveBSpec) (p : Space (segmentCount S)) :
    Space (segmentCount S) × ℝ :=
  (p, layerInput S.left.count S.right.count (parameterCount S) p)

theorem endpointParameters_analytic (S : AdditiveBSpec) (p : Space (segmentCount S)) :
    AnalyticAt ℝ (endpointParameters S) p :=
  analyticAt_id.prod (layerInput_analytic _ _ _ p (mem_univ _))

/-- An independent endpoint flow reconstructs the original state for every
admitted old tuple whose exact strip arguments enter its ordinary room. -/
theorem endpoint_flow_original_identity {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S)
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (U : Set (Space (segmentCount S) × ℝ))
    (Φ : (Space (segmentCount S) × ℝ) × ℝ → ℝ)
    (initial : ∀ w ∈ U, Φ (w, 0) = w.2)
    (solution : ∀ w ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      (w.1, t, Φ (w, t)) ∈ endpointDomain S ∧
      HasDerivAt (fun u => Φ (w, u)) (endpointField S (w.1, t, Φ (w, t))) t)
    (x : Space a) (hx : x ∈ K.domain) (s h : ℝ) (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hfit : s + h ≤ additiveBActionLength C x)
    (hw : endpointParameters S (segmentPoint C x 0 s h) ∈ U) :
    Φ (endpointParameters S (segmentPoint C x 0 s h), 1) =
      additiveBActionState C x (s + h) := by
  let p := segmentPoint C x 0 s h
  let w := endpointParameters S p
  let z := fun t => additiveBActionState C x (s + h * t)
  have hz : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt z (endpointField S (p, t, z t)) t := fun t ht =>
    endpoint_working_derivative C workingRoom hx hs hh hfit ht
  have hz0 : w.2 = z 0 := by
    change layerInput _ _ _ (segmentPoint C x 0 s h) = _
    change (layerEquiv _ _ _ (segmentPoint C x 0 s h)).2.2.2.1 = _
    simp only [segmentPoint_layout, segmentLayout, sub_zero, z, mul_zero, add_zero]
  have heq : EqOn (fun t => Φ (w, t)) z (Icc (0 : ℝ) 1) := by
    apply Hilbert16.Flows.eqOn_Icc_of_analytic_right
      (Hilbert16.Flows.analyticOnNhd_slice (endpointField_analytic S) p)
    · exact HasDerivAt.continuousOn fun t ht => (solution w hw t ht).2
    · exact fun t ht => (solution w hw t ht).1
    · exact fun t ht => ((solution w hw t (Ico_subset_Icc_self ht)).2).hasDerivWithinAt
    · exact HasDerivAt.continuousOn hz
    · exact fun t ht => (hz t (Ico_subset_Icc_self ht)).hasDerivWithinAt
    · exact (initial w hw).trans hz0
  simpa only [w, p, z, mul_one] using heq (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)

end Hilbert16.RawPackets.AdditiveBActionNormalization
