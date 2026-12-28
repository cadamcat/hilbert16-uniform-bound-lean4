import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionIndependent
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOrderedField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionResidualODEField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionRealField
import Hilbert16.TerminalModels.StableKernel
import Hilbert16.TerminalModels.StableRealField
/-! # Full original trajectories reconstructed from the residual action source -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

set_option maxHeartbeats 1000000 in
/-- The actual residual flow agrees with the original action trajectory on
the whole remaining interval. Analytic uniqueness uses the full original
source, so no small residual state bound is assumed for the old curve.
Source: 10-terminal.tex:333–347,890–945,973–1029. -/
theorem additiveA_action_residual_flow_identity {a d : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S)
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    {center : Space (S.ordinaryDimension + S.slow.count + 2)}
    (b : AdditiveAActionStableField S center) (B : StableResidualField b.spec center)
    {J : ScalarKernel d} (D : StableCertificate J B.spec)
    (x : Space a) (hx : x ∈ K.domain) (y : Space d) (hy : y ∈ J.domain)
    (θ : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hclock : (D.layout y).1 = (1 - θ) * additiveAActionLength C x)
    (hparameter : (D.layout y).2.2 = stableResidualParameter (additiveAActionSlowParameters C x) θ)
    (hinitial : (D.layout y).2.1 = additiveAActionState C x θ) :
    ∀ t ∈ Icc (0 : ℝ) 1, J.solution y t = additiveAActionState C x (θ + (1 - θ) * t) := by
  let ξ := additiveAActionSlowParameters C x
  let F := additiveAActionResidualODEField S ξ θ (D.layout y).1
  let O := additiveAActionResidualODEDomain S ξ θ
  let z : ℝ → ℝ := fun t => additiveAActionState C x (θ + (1 - θ) * t)
  have hF : AnalyticOnNhd ℝ F O := additiveAActionResidualODEField_analytic S ξ θ _
  have htime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : θ + (1 - θ) * t ∈ Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith [ht.1, ht.2, mul_nonneg (by linarith : 0 ≤ 1 - θ) ht.1]
  have hnewroom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      complexify (stableSlowArgument (stableResidualParameter ξ θ) t (J.solution y t)) ∈
        B.field.domain := by
    have hparam := ((D.admitted y).mp hy).2.2.trans D.parameterSlack_small
    have hstate := D.trajectory_room y hy t ht
    have hr := stableSlowArgument_room B.spec (D.layout y).2.2 hparam t (J.solution y t) ht hstate
    rw [hparameter] at hr
    exact hr
  have hnewdomain (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t, J.solution y t) ∈ O :=
    additiveAActionResidualODEDomain_of_source b B ξ θ t _ (hnewroom t ht)
  have hnew (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (J.solution y) (F (t, J.solution y t)) t := by
    have hd := J.solution_derivative y hy t ht
    have hf : J.field (y, t, J.solution y t) = -(D.layout y).1 * J.solution y t +
        B.spec.field.realValue (stableSlowArgument (D.layout y).2.2 t (J.solution y t)) := by
      simpa only [stableSlowArgument_nested] using
        D.field_identity y t (J.solution y t) (J.solution_room y hy t ht) hy
    rw [hparameter] at hf
    change J.field (y, t, J.solution y t) = -(D.layout y).1 * J.solution y t +
      B.field.realValue (stableSlowArgument (stableResidualParameter ξ θ) t (J.solution y t)) at hf
    rw [additiveAActionResidualField_real b B ξ θ t _ (hnewroom t ht)] at hf
    have heq : J.field (y, t, J.solution y t) = F (t, J.solution y t) := by
      dsimp only [F]
      rw [additiveAActionResidualODEField_real S ξ θ _ _ (hnewdomain t ht)]
      exact hf
    exact hd.congr_deriv heq
  have hold (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt z (F (t, z t)) t := by
    have hscale : HasDerivAt (fun s : ℝ => θ + (1 - θ) * s) (1 - θ) t := by
      simpa using ((hasDerivAt_id t).const_mul (1 - θ)).const_add θ
    have hd := (additiveAActionState_derivative C hx (htime t ht)).comp t hscale
    have hroom := additiveAActionSlowDomain_of_independent S _ _ _ _ _ _ _
      (additiveAActionIndependentDomain_original C working hx (htime t ht))
    have hdomain : (t, z t) ∈ O := by
      simpa only [O, additiveAActionResidualODEDomain, Set.mem_setOf_eq, stableResidualODEArgument,
        ξ, z, additiveAActionSlowParameters] using hroom
    have hf := additiveAActionIndependentField_forcing S (C.layout x).2.2.2.2.2
      (C.layout x).2.2.2.1 (C.layout x).2.2.1
      (additiveAActionLength C x / (C.layout x).1) (additiveAActionLength C x)
      (θ + (1 - θ) * t) (z t)
    convert hd using 1
    · rfl
    · change F (t, z t) = additiveAActionIndependentField S
        (additiveAActionParameters C x, θ + (1 - θ) * t, fun _ => z t) 0 * (1 - θ)
      dsimp only [F]
      rw [additiveAActionResidualODEField_real S ξ θ _ _ hdomain, hclock]
      change _ = additiveAActionIndependentField S
        (actionParameter (C.layout x).2.2.2.2.2 (C.layout x).2.2.2.1 (C.layout x).2.2.1
          (additiveAActionLength C x / (C.layout x).1) (additiveAActionLength C x),
          θ + (1 - θ) * t, fun _ => z t) 0 * (1 - θ)
      rw [hf]
      dsimp only [ξ, additiveAActionSlowParameters, stableResidualODEArgument]
      ring
  have hinit : J.solution y 0 = z 0 := by
    calc J.solution y 0 = J.input y := J.solution_initial y hy
      _ = (D.layout y).2.1 := D.input_identity y hy
      _ = additiveAActionState C x θ := hinitial
      _ = z 0 := by simp only [z, mul_zero, add_zero]
  exact Hilbert16.Flows.eqOn_Icc_of_analytic_right hF
    (HasDerivAt.continuousOn hnew) hnewdomain
    (fun t ht => (hnew t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (HasDerivAt.continuousOn hold)
    (fun t ht => (hold t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hinit

end Hilbert16.RawPackets
