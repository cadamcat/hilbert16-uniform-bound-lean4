import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFiniteRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFiniteTrajectory
/-! # Ordinary extensions of the original damped additive transfer -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAFiniteInitial (x : Space a) : Space a × ℝ := (x, (C.layout x).2.2.2.2.1)

theorem additiveAFiniteInitial_analytic (x : Space a) : AnalyticAt ℝ (additiveAFiniteInitial C) x := by
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hi := analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp
    (analyticAt_snd.comp (analyticAt_snd.comp hl))))
  exact analyticAt_id.prod hi

/-- The analytic ordinary transfer agrees with the original transfer on
its full common open independent domain. Source: 10-terminal.tex:890–945. -/
theorem additiveAFiniteFlow_original_identity (U : Set (Space a × ℝ))
    (Φ : (Space a × ℝ) × ℝ → ℝ) (initial : ∀ w ∈ U, Φ (w, 0) = w.2)
    (solution : ∀ w ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      (w.1, t, Φ (w, t)) ∈ additiveAFiniteDomain C ∧
      HasDerivAt (fun s => Φ (w, s)) (additiveAFiniteField C (w.1, t, Φ (w, t))) t)
    (x : Space a) (hx : x ∈ K.domain) (hw : additiveAFiniteInitial C x ∈ U) :
    Φ (additiveAFiniteInitial C x, 1) = K.transfer x := by
  have heq : EqOn (fun t => Φ (additiveAFiniteInitial C x, t))
      (K.solution x) (Icc (0 : ℝ) 1) := by
    apply Hilbert16.Flows.eqOn_Icc_of_analytic_right
      (Hilbert16.Flows.analyticOnNhd_slice (additiveAFiniteField_analytic C) x)
    · exact HasDerivAt.continuousOn fun t ht => (solution _ hw t ht).2
    · intro t ht
      exact (solution _ hw t ht).1
    · intro t ht
      exact ((solution _ hw t (Ico_subset_Icc_self ht)).2).hasDerivWithinAt
    · exact HasDerivAt.continuousOn (additiveAFiniteField_original_derivative C x hx)
    · intro t ht
      exact (additiveAFiniteField_original_derivative C x hx t (Ico_subset_Icc_self ht)).hasDerivWithinAt
    · exact (initial _ hw).trans ((K.solution_initial x hx).trans (C.input_identity x hx)).symm
  have h := heq (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  have htransfer := K.transfer_identity x hx
  dsimp at h
  linarith

/-- The original independent working-room bounds construct the analytic
transfer extension at every actual finite limit, for either time direction.
Source: 10-terminal.tex:333–347,973–1029; 11-counting.tex:772–789. -/
theorem additiveA_finite_corner_extension
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto sequence atTop (𝓝 limit)) :
    ∃ (U : Set (Space a)) (f : Space a → ℝ), IsOpen U ∧ limit ∈ U ∧
      AnalyticOnNhd ℝ f U ∧ EqOn f K.transfer (U ∩ K.domain) := by
  obtain ⟨z, hz, hd, hr⟩ := additiveA_finite_corner_trajectory C working sequence admitted limit converges
  obtain ⟨V, δ, Φ, hV, hV₀, hδ, hΦ, hinitial, hode, _⟩ :=
    Hilbert16.Flows.exists_analytic_flow_along (additiveAFiniteDomain_open C)
      (additiveAFiniteField_analytic C) limit z
      (fun t ht => additiveA_finite_limit_room C working sequence admitted limit converges t ht _ (hr t ht)) hd
  have htime : Icc (0 : ℝ) 1 ⊆ Ioo (-δ) (1 + δ) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let U := additiveAFiniteInitial C ⁻¹' V
  let f := fun x => Φ (additiveAFiniteInitial C x, 1)
  refine ⟨U, f, hV.preimage
    (continuous_iff_continuousAt.mpr fun x => (additiveAFiniteInitial_analytic C x).continuousAt), ?_, ?_, ?_⟩
  · change (limit, (C.layout limit).2.2.2.2.1) ∈ V
    simpa only [hz] using hV₀
  · intro x hx
    exact (hΦ (additiveAFiniteInitial C x, 1) ⟨hx, htime (by norm_num)⟩).comp
      (f := fun y : Space a => (additiveAFiniteInitial C y, (1 : ℝ)))
      ((additiveAFiniteInitial_analytic C x).prod analyticAt_const)
  · intro x hx
    exact additiveAFiniteFlow_original_identity C V Φ hinitial
      (fun w hw t ht => hode w hw t (htime ht)) x hx.2 hx.1

end Hilbert16.RawPackets
