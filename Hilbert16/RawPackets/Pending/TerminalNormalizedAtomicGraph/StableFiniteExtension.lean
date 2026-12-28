import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableFiniteTrajectory
import Hilbert16.TerminalModels.StableRealField
/-! # Analytic extensions at finite stable clock corners -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

def stableFiniteInitial {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (x : Space a) : (ℝ × Space S.ordinaryDimension) × ℝ :=
  (stableFiniteParameters C x, (C.layout x).2.1)

theorem stableFiniteInitial_analytic {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (x : Space a) : AnalyticAt ℝ (stableFiniteInitial C) x :=
  (stableFiniteParameters_analytic C x).prod (analyticAt_fst.comp (analyticAt_snd.comp (C.layout.toContinuousLinearMap.analyticAt x)))

/-- Any analytic flow for the independent stable field agrees with the
original transfer on their common open old-argument domain.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem stableFiniteFlow_original_identity {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (U : Set ((ℝ × Space S.ordinaryDimension) × ℝ))
    (Φ : ((ℝ × Space S.ordinaryDimension) × ℝ) × ℝ → ℝ)
    (initial : ∀ w ∈ U, Φ (w, 0) = w.2)
    (solution : ∀ w ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      (w.1, t, Φ (w, t)) ∈ stableFiniteDomain S ∧
      HasDerivAt (fun s => Φ (w, s)) (stableFiniteField S (w.1, t, Φ (w, t))) t)
    (x : Space a) (hx : x ∈ K.domain) (hw : stableFiniteInitial C x ∈ U) :
    Φ (stableFiniteInitial C x, 1) = K.transfer x := by
  have heq : EqOn (fun t => Φ (stableFiniteInitial C x, t)) (K.solution x)
      (Icc (0 : ℝ) 1) := by
    apply Hilbert16.Flows.eqOn_Icc_of_analytic_right
      (Hilbert16.Flows.analyticOnNhd_slice (stableFiniteField_analytic S)
        (stableFiniteParameters C x))
    · exact HasDerivAt.continuousOn fun t ht => (solution _ hw t ht).2
    · intro t ht
      exact (solution _ hw t ht).1
    · intro t ht
      exact ((solution _ hw t (Ico_subset_Icc_self ht)).2).hasDerivWithinAt
    · exact HasDerivAt.continuousOn (stableFiniteField_original_derivative C x hx)
    · intro t ht
      exact (stableFiniteField_original_derivative C x hx t (Ico_subset_Icc_self ht)).hasDerivWithinAt
    · exact (initial _ hw).trans
        ((K.solution_initial x hx).trans (C.input_identity x hx)).symm
  exact (heq (by norm_num)).trans (K.transfer_identity x hx).symm

/-- The retained smaller state disk produces an analytic extension near
an actual finite limit of the old independent stable arguments. The limit
may lie on a vanishing admitted margin; the larger analytic field and the
working-state bound are the extension inputs.
Source: 10-terminal.tex:973–1029; 11-counting.tex:772–789. -/
theorem stable_finite_corner_extension {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (working : (PrimitiveCertificate.stable S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto sequence atTop (𝓝 limit)) :
    ∃ (U : Set (Space a)) (f : Space a → ℝ), IsOpen U ∧ limit ∈ U ∧
      AnalyticOnNhd ℝ f U ∧ EqOn f K.transfer (U ∩ K.domain) := by
  obtain ⟨z, hz, hd, hr⟩ := stable_finite_corner_trajectory C working sequence admitted limit converges
  have hparam : ‖(C.layout limit).2.2 - S.parameterCenter‖ < S.parameterRadius := by
    have hlayout := C.layout.continuous.tendsto limit |>.comp converges
    have hpar := ((continuous_snd.comp continuous_snd).tendsto (C.layout limit)).comp hlayout
    exact (le_of_tendsto (hpar.sub_const S.parameterCenter |>.norm)
      (Eventually.of_forall fun n => ((C.admitted _).mp (admitted n)).2.2.le)).trans_lt
        C.parameterSlack_small
  have hroom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (stableFiniteParameters C limit, t, z t) ∈ stableFiniteDomain S :=
    stableSlowArgument_room S _ hparam t (z t) ht (hr t ht)
  obtain ⟨V, δ, Φ, hV, hV₀, hδ, hΦ, hinitial, hode, _⟩ :=
    Hilbert16.Flows.exists_analytic_flow_along (stableFiniteDomain_open S)
      (stableFiniteField_analytic S) (stableFiniteParameters C limit) z hroom hd
  have htime : Icc (0 : ℝ) 1 ⊆ Ioo (-δ) (1 + δ) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let U := stableFiniteInitial C ⁻¹' V
  let f := fun x => Φ (stableFiniteInitial C x, 1)
  refine ⟨U, f, hV.preimage
    (continuous_iff_continuousAt.mpr fun x => (stableFiniteInitial_analytic C x).continuousAt),
    ?_, ?_, ?_⟩
  · change (stableFiniteParameters C limit, (C.layout limit).2.1) ∈ V
    simpa only [hz] using hV₀
  · intro x hx
    exact (hΦ (stableFiniteInitial C x, 1) ⟨hx, htime (by norm_num)⟩).comp
      (f := fun y : Space a => (stableFiniteInitial C y, (1 : ℝ)))
      ((stableFiniteInitial_analytic C x).prod analyticAt_const)
  · intro x hx
    exact stableFiniteFlow_original_identity C V Φ hinitial
      (fun w hw t ht => hode w hw t (htime ht)) x hx.2 hx.1

end Hilbert16.RawPackets
