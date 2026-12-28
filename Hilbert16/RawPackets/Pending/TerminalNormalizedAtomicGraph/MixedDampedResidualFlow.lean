import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedBroadRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedResidualField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowHolomorphic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.TerminalModels.StableKernel
import Hilbert16.TerminalModels.StableRealField
/-! # Exact reconstruction of mixed passages from residual stable flows -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

/-- The residual source solution reconstructs the original mixed flow
on its entire remaining interval. The old trajectory need not lie in
the new small source disk. All slow coefficients remain independent.
Source: 10-terminal.tex:890–945,973–1029; 07-regular.tex:41–45. -/
theorem mixed_damped_residual_flow_identity {a d : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (hdamp : S.damped = true)
    {center : Space (mixedDampedParameterCount S)} (b : MixedDampedSlowField S center)
    (B : StableResidualField b.spec b.spec.parameterCenter) {J : ScalarKernel d}
    (D : StableCertificate J B.spec) (x : Space a) (hx : x ∈ K.domain)
    (y : Space d) (hy : y ∈ J.domain) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hclock : (D.layout y).1 = (1 - δ) * (C.layout x).2.1)
    (hparameter : (D.layout y).2.2 = stableResidualParameter (mixedDampedSlowParameters C x) δ)
    (hinitial : (D.layout y).2.1 = K.solution x δ) :
    ∀ t ∈ Icc (0 : ℝ) 1, J.solution y t = K.solution x (δ + (1 - δ) * t) := by
  let ξ := mixedDampedSlowParameters C x
  let F := mixedDampedResidualODEField S ξ δ (D.layout y).1
  let O := mixedDampedResidualODEDomain S ξ δ
  let z : ℝ → ℝ := fun t => K.solution x (δ + (1 - δ) * t)
  have hF : AnalyticOnNhd ℝ F O := mixedDampedResidualODEField_analytic S ξ δ _
  have htime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      δ + (1 - δ) * t ∈ Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith [ht.1, ht.2, mul_nonneg (by linarith : 0 ≤ 1 - δ) ht.1]
  have hnewroom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      complexify (stableSlowArgument (stableResidualParameter ξ δ) t (J.solution y t)) ∈
        B.field.domain := by
    have hparam := ((D.admitted y).mp hy).2.2.trans D.parameterSlack_small
    have hstate := D.trajectory_room y hy t ht
    have hr := stableSlowArgument_room B.spec (D.layout y).2.2 hparam t (J.solution y t) ht hstate
    rw [hparameter] at hr
    exact hr
  have hnew (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (J.solution y) (F (t, J.solution y t)) t := by
    have hderiv := J.solution_derivative y hy t ht
    have hf : J.field (y, t, J.solution y t) = -(D.layout y).1 * J.solution y t +
        B.spec.field.realValue (stableSlowArgument (D.layout y).2.2 t (J.solution y t)) := by
      simpa only [stableSlowArgument_nested] using
        D.field_identity y t (J.solution y t) (J.solution_room y hy t ht) hy
    rw [hparameter] at hf
    change J.field (y, t, J.solution y t) = -(D.layout y).1 * J.solution y t +
      B.field.realValue (stableSlowArgument (stableResidualParameter ξ δ) t (J.solution y t)) at hf
    rw [B.real_field ξ δ t _ (hnewroom t ht)] at hf
    change J.field (y, t, J.solution y t) = -(D.layout y).1 * J.solution y t +
      (1 - δ) * b.field.realValue (stableSlowArgument (p := mixedDampedParameterCount S)
        ξ (δ + (1 - δ) * t) (J.solution y t)) at hf
    rw [b.broad_realValue] at hf
    simpa only [F, mixedDampedResidualODEField, stableResidualODEArgument, ξ, hf] using hderiv
  have hold (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt z (F (t, z t)) t := by
    have hscale : HasDerivAt (fun s : ℝ => δ + (1 - δ) * s) (1 - δ) t := by
      simpa using ((hasDerivAt_id t).const_mul (1 - δ)).const_add δ
    have hderiv := (K.solution_derivative x hx _ (htime t ht)).comp t hscale
    have hf := mixed_damped_original_broad_field C hdamp x hx (δ + (1 - δ) * t)
      (z t) (K.solution_room x hx _ (htime t ht))
    convert hderiv using 1
    · rfl
    · dsimp only [F, mixedDampedResidualODEField, stableResidualODEArgument, ξ]
      rw [hclock, hf]
      ring
  have hinit : J.solution y 0 = z 0 := by
    calc J.solution y 0 = J.input y := J.solution_initial y hy
      _ = (D.layout y).2.1 := D.input_identity y hy
      _ = K.solution x δ := hinitial
      _ = z 0 := by simp only [z, mul_zero, add_zero]
  apply Hilbert16.Flows.eqOn_Icc_of_analytic_right hF
    (HasDerivAt.continuousOn hnew) _
    (fun t ht => (hnew t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (HasDerivAt.continuousOn hold)
    (fun t ht => (hold t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hinit
  intro t ht
  change complexify (stableResidualODEArgument ξ δ (t, J.solution y t)) ∈ mixedDampedSlowDomain S
  apply b.source_domain
  have harg := B.source_domain (hnewroom t ht)
  change stableResidualArgument (complexify _) ∈ b.field.domain at harg
  simpa only [stableResidualArgument_complexify, stableResidualArgument_real_slow,
    stableResidualODEArgument] using harg

end Hilbert16.RawPackets
