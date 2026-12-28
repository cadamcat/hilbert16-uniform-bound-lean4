import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteTrajectory
/-! # Analytic extensions at finite layer clock corners -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

def layerFiniteInitial {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (x : Space a) : LayerFiniteParameters S × ℝ :=
  (C.layout x, (C.layout x).2.2.2.1 - S.base.stateCenter)

theorem layerFiniteInitial_analytic {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (x : Space a) : AnalyticAt ℝ (layerFiniteInitial C) x :=
  (C.layout.toContinuousLinearMap.analyticAt x).prod
    ((analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp
      (C.layout.toContinuousLinearMap.analyticAt x))))).sub analyticAt_const)

/-- Any analytic flow for the independent layer field agrees with the
original transfer on their common open old-argument domain.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem layerFiniteFlow_original_identity {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (U : Set (LayerFiniteParameters S × ℝ))
    (Φ : (LayerFiniteParameters S × ℝ) × ℝ → ℝ)
    (initial : ∀ w ∈ U, Φ (w, 0) = w.2)
    (solution : ∀ w ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      (w.1, t, Φ (w, t)) ∈ layerFiniteDomain S ∧
      HasDerivAt (fun s => Φ (w, s)) (layerFiniteField S (w.1, t, Φ (w, t))) t)
    (x : Space a) (hx : x ∈ K.domain) (hw : layerFiniteInitial C x ∈ U) :
    Φ (layerFiniteInitial C x, 1) + S.base.stateCenter = K.transfer x := by
  have heq : EqOn (fun t => Φ (layerFiniteInitial C x, t)) (fun t => K.solution x t - S.base.stateCenter)
      (Icc (0 : ℝ) 1) := by
    apply Hilbert16.Flows.eqOn_Icc_of_analytic_right
      (Hilbert16.Flows.analyticOnNhd_slice (layerFiniteField_analytic S)
        (C.layout x))
    · exact HasDerivAt.continuousOn fun t ht => (solution _ hw t ht).2
    · intro t ht
      exact (solution _ hw t ht).1
    · intro t ht
      exact ((solution _ hw t (Ico_subset_Icc_self ht)).2).hasDerivWithinAt
    · exact HasDerivAt.continuousOn (layerFiniteField_original_derivative C x hx)
    · intro t ht
      exact (layerFiniteField_original_derivative C x hx t (Ico_subset_Icc_self ht)).hasDerivWithinAt
    · exact (initial _ hw).trans
        (congrArg (fun v => v - S.base.stateCenter)
          ((K.solution_initial x hx).trans (C.input_identity x hx))).symm
  have h := heq (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  have htransfer := K.transfer_identity x hx
  dsimp at h
  linarith

/-- The retained smaller state disk produces an analytic extension near
an actual finite limit of the old independent layer arguments. The limit
may lie on a vanishing admitted margin; the larger analytic field and the
working-state bound are the extension inputs.
Source: 10-terminal.tex:973–1029; 11-counting.tex:772–789. -/
theorem layer_finite_corner_extension {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (working : (PrimitiveCertificate.layer S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto sequence atTop (𝓝 limit)) :
    ∃ (U : Set (Space a)) (f : Space a → ℝ), IsOpen U ∧ limit ∈ U ∧
      AnalyticOnNhd ℝ f U ∧ EqOn f K.transfer (U ∩ K.domain) := by
  obtain ⟨z, hz, hd, hr⟩ := layer_finite_corner_trajectory C working sequence admitted limit converges
  have hlayout := C.layout.continuous.tendsto limit |>.comp converges
  let B := layerFiniteParameterBox S (|(C.layout limit).1| + 1)
    C.amplitude C.inputRadius C.parameterSlack
  have htail : ∀ᶠ n in atTop, C.layout (sequence n) ∈ B := by
    have hq := ((continuous_fst.tendsto (C.layout limit)).comp hlayout).abs.eventually
      (gt_mem_nhds (lt_add_one |(C.layout limit).1|))
    filter_upwards [hq] with n hn
    have ha := (C.admitted _).mp (admitted n)
    refine ⟨⟨C.threshold_positive.le.trans ha.1.le, (le_abs_self _).trans hn.le⟩, ?_, ?_, ?_, ?_⟩
    · simpa [mem_closedBall, dist_zero_right] using ha.2.1.le
    · simpa [mem_closedBall, dist_zero_right] using ha.2.2.1.le
    · simpa [mem_closedBall, Real.dist_eq] using ha.2.2.2.1.le
    · simpa [mem_closedBall, dist_eq_norm] using ha.2.2.2.2.le
  have hp : C.layout limit ∈ B :=
    (layerFiniteParameterBox_compact S _ _ _ _).isClosed.mem_of_tendsto hlayout htail
  have hroom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (C.layout limit, t, z t) ∈ layerFiniteDomain S := by
    have harg := layerFiniteBox_subset S (|(C.layout limit).1| + 1) C.amplitude C.inputRadius C.parameterSlack
      (|z t|) C.amplitude_small C.parameterSlack_small (hr t ht)
    exact harg ⟨hp, ht, abs_le.mp le_rfl⟩
  obtain ⟨V, δ, Φ, hV, hV₀, hδ, hΦ, hinitial, hode, _⟩ :=
    Hilbert16.Flows.exists_analytic_flow_along (layerFiniteDomain_open S)
      (layerFiniteField_analytic S) (C.layout limit) z hroom hd
  have htime : Icc (0 : ℝ) 1 ⊆ Ioo (-δ) (1 + δ) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let U := layerFiniteInitial C ⁻¹' V
  let f := fun x => Φ (layerFiniteInitial C x, 1) + S.base.stateCenter
  refine ⟨U, f, hV.preimage
    (continuous_iff_continuousAt.mpr fun x => (layerFiniteInitial_analytic C x).continuousAt),
    ?_, ?_, ?_⟩
  · change (C.layout limit, (C.layout limit).2.2.2.1 - S.base.stateCenter) ∈ V
    simpa only [hz] using hV₀
  · intro x hx
    exact (hΦ (layerFiniteInitial C x, 1) ⟨hx, htime (by norm_num)⟩).comp
      (f := fun y : Space a => (layerFiniteInitial C y, (1 : ℝ)))
      ((layerFiniteInitial_analytic C x).prod analyticAt_const) |>.add analyticAt_const
  · intro x hx
    exact layerFiniteFlow_original_identity C V Φ hinitial
      (fun w hw t ht => hode w hw t (htime ht)) x hx.2 hx.1

end Hilbert16.RawPackets
