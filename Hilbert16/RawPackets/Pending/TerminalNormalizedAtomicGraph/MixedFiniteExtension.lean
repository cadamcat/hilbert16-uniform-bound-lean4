import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteTrajectory
/-! # Analytic extensions at finite mixed clock corners -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

def mixedFiniteInitial {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) : MixedFiniteParameters S × ℝ :=
  (C.layout x, (C.layout x).2.2.2.2.1 - S.stateCenter)

theorem mixedFiniteInitial_analytic {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) : AnalyticAt ℝ (mixedFiniteInitial C) x :=
  (C.layout.toContinuousLinearMap.analyticAt x).prod
    ((analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp
      (analyticAt_snd.comp (C.layout.toContinuousLinearMap.analyticAt x)))))).sub analyticAt_const)

/-- Any analytic flow for the independent mixed field agrees with the
original transfer on their common open old-argument domain.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem mixedFiniteFlow_original_identity {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (U : Set (MixedFiniteParameters S × ℝ))
    (Φ : (MixedFiniteParameters S × ℝ) × ℝ → ℝ)
    (initial : ∀ w ∈ U, Φ (w, 0) = w.2)
    (solution : ∀ w ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      (w.1, t, Φ (w, t)) ∈ mixedFiniteDomain S ∧
      HasDerivAt (fun s => Φ (w, s)) (mixedFiniteField S (w.1, t, Φ (w, t))) t)
    (x : Space a) (hx : x ∈ K.domain) (hw : mixedFiniteInitial C x ∈ U) :
    Φ (mixedFiniteInitial C x, 1) + S.stateCenter = K.transfer x := by
  have heq : EqOn (fun t => Φ (mixedFiniteInitial C x, t)) (fun t => K.solution x t - S.stateCenter)
      (Icc (0 : ℝ) 1) := by
    apply Hilbert16.Flows.eqOn_Icc_of_analytic_right
      (Hilbert16.Flows.analyticOnNhd_slice (mixedFiniteField_analytic S)
        (C.layout x))
    · exact HasDerivAt.continuousOn fun t ht => (solution _ hw t ht).2
    · intro t ht
      exact (solution _ hw t ht).1
    · intro t ht
      exact ((solution _ hw t (Ico_subset_Icc_self ht)).2).hasDerivWithinAt
    · exact HasDerivAt.continuousOn (mixedFiniteField_original_derivative C x hx)
    · intro t ht
      exact (mixedFiniteField_original_derivative C x hx t (Ico_subset_Icc_self ht)).hasDerivWithinAt
    · exact (initial _ hw).trans
        (congrArg (fun v => v - S.stateCenter)
          ((K.solution_initial x hx).trans (C.input_identity x hx))).symm
  have h := heq (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  have htransfer := K.transfer_identity x hx
  dsimp at h
  linarith

/-- The retained smaller state disk produces an analytic extension near
an actual finite limit of the old independent mixed arguments. The limit
may lie on a vanishing admitted margin; the larger analytic field and the
working-state bound are the extension inputs.
Source: 10-terminal.tex:973–1029; 11-counting.tex:772–789. -/
theorem mixed_finite_corner_extension {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto sequence atTop (𝓝 limit)) :
    ∃ (U : Set (Space a)) (f : Space a → ℝ), IsOpen U ∧ limit ∈ U ∧
      AnalyticOnNhd ℝ f U ∧ EqOn f K.transfer (U ∩ K.domain) := by
  obtain ⟨z, hz, hd, hroom⟩ := mixed_finite_corner_trajectory C working sequence admitted limit converges
  obtain ⟨V, δ, Φ, hV, hV₀, hδ, hΦ, hinitial, hode, _⟩ :=
    Hilbert16.Flows.exists_analytic_flow_along (mixedFiniteDomain_open S)
      (mixedFiniteField_analytic S) (C.layout limit) z hroom hd
  have htime : Icc (0 : ℝ) 1 ⊆ Ioo (-δ) (1 + δ) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let U := mixedFiniteInitial C ⁻¹' V
  let f := fun x => Φ (mixedFiniteInitial C x, 1) + S.stateCenter
  refine ⟨U, f, hV.preimage
    (continuous_iff_continuousAt.mpr fun x => (mixedFiniteInitial_analytic C x).continuousAt),
    ?_, ?_, ?_⟩
  · change (C.layout limit, (C.layout limit).2.2.2.2.1 - S.stateCenter) ∈ V
    simpa only [hz] using hV₀
  · intro x hx
    exact (hΦ (mixedFiniteInitial C x, 1) ⟨hx, htime (by norm_num)⟩).comp
      (f := fun y : Space a => (mixedFiniteInitial C y, (1 : ℝ)))
      ((mixedFiniteInitial_analytic C x).prod analyticAt_const) |>.add analyticAt_const
  · intro x hx
    exact mixedFiniteFlow_original_identity C V Φ hinitial
      (fun w hw t ht => hode w hw t (htime ht)) x hx.2 hx.1

end Hilbert16.RawPackets
