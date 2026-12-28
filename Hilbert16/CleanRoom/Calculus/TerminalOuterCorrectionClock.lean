import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TerminalCutoffClock
import Hilbert16.CleanRoom.Calculus.TerminalInnerComparisonClock
import Hilbert16.CleanRoom.Calculus.TerminalOuterRateClock
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CompatibleRates
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.Envelope
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.LogLift
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.UniformDecay
/-! # Compatible analytic rates and logarithms on ready cuts

The common error estimates for the Cauchy correction and its logarithm
apply on prescribed forward cuts while preserving the original clock allowance.
Source: `03-separation.tex:91–112,372–433,1335–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

theorem exists_fullCoupledRate_correction_threshold_on_ready_cuts_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (M K : ℝ), 0 < M ∧ 0 < K ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (ub : ℝ), 0 ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        ∀ r : Fin m, p ≤ r →
        let U := fullCoupledDomain (A.test i).geometry p ∩ {z : ℂ | ub < z.re}
        let a := zeroExtendedPathDefect U (fullCoupledRate G i r)
        Integrable a ∧
        (∀ z, ‖a z‖ ≤ M * stripSourceEnvelope (-1) 1 0 z) ∧
        DifferentiableOn ℂ (fun z => fullCoupledRate G i r z -
          (Complex.I / 2) * areaCauchyTransform a z) U ∧
        Continuous (fun z => (Complex.I / 2) * areaCauchyTransform a z) ∧
        (∀ z, ‖(Complex.I / 2) * areaCauchyTransform a z‖ ≤ K * Real.exp (-ub)) ∧
        Tendsto (fun z => (Complex.I / 2) * areaCauchyTransform a z)
          (comap Complex.re atTop) (𝓝 0) := by
  obtain ⟨rateFar, M, hM, decayClock, hQ, hdecay⟩ :=
    exists_fullCoupledRate_defect_decay_clockWithin G Q clock
  obtain ⟨far, farClock, hbase, hcontrol⟩ :=
    exists_coupled_threshold_error_and_height_clockWithin rateFar decayClock zero_lt_one
  obtain ⟨C₀, hC₀, hcorrection⟩ := exists_zeroExtendedPathDefect_correction_bound
  let K := C₀ * 3 * M
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨far, M, K, hM, hK, farClock, fun i u h => hQ i u (hbase i u h), ?_⟩
  intro i ub hub hanchor hcutReady r hpr
  let U := fullCoupledDomain (A.test i).geometry p ∩ {z : ℂ | ub < z.re}
  have hU : IsOpen U :=
    (fullCoupledDomain_isOpen Q i).inter (isOpen_lt continuous_const Complex.continuous_re)
  have hready {z : ℂ} (hz : z ∈ U) : far.threshold.Ready (A.test i).path z.re :=
    hcutReady z.re hz.2.le
  have hstrip : ∀ z ∈ U, ub < z.re ∧ z.im ∈ Icc (-1 : ℝ) 1 := by
    intro z hz
    obtain ⟨sign, hsign⟩ := hz.1
    obtain ⟨j, _, hband, _⟩ := hsign
    have hpath := path_start_lt_of_band_mem (A.test i).geometry hband
    have him := (hcontrol i z.re (hready hz) ((A.test i).geometry.commonStart_lt_of_mem_room hband)).2 sign j z rfl hband
    exact ⟨hz.2, abs_le.mp him⟩
  have hbound : ∀ z ∈ U, ‖pathDefect (fullCoupledRate G i r) z‖ ≤ M * Real.exp (-z.re) := by
    intro z hz
    exact hdecay i r z hpr hz.1 (hanchor.trans hz.2.le) (hbase i z.re (hready hz))
  obtain ⟨hint, hhol, hcont, hnorm, hlim⟩ := hcorrection U (fullCoupledRate G i r)
    (-1) 1 ub M hU ((contDiffOn_fullCoupledRate Q i r hpr).mono inter_subset_left)
    (by norm_num) hM.le hstrip hbound
  refine ⟨hint, ?_, hhol, hcont, ?_, hlim⟩
  · apply norm_zeroExtendedPathDefect_le hM.le _ hbound
    intro z hz
    exact ⟨hub.trans_lt hz.2, (hstrip z hz).2⟩
  · intro z
    simpa only [show (1 + ((1 : ℝ) - -1)) = 3 by norm_num, K] using hnorm z


theorem exists_fullCoupledRate_correction_common_error_on_ready_cuts_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ) (error : VanishingModulus), 0 < K ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (ub : ℝ), 0 ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        ∀ r : Fin m, p ≤ r →
        let U := fullCoupledDomain (A.test i).geometry p ∩ {z : ℂ | ub < z.re}
        let a := zeroExtendedPathDefect U (fullCoupledRate G i r)
        Integrable a ∧
        DifferentiableOn ℂ (fun z => fullCoupledRate G i r z -
          (Complex.I / 2) * areaCauchyTransform a z) U ∧
        Continuous (fun z => (Complex.I / 2) * areaCauchyTransform a z) ∧
        (∀ z, ‖(Complex.I / 2) * areaCauchyTransform a z‖ ≤ K * Real.exp (-ub)) ∧
        (∀ z, ‖(Complex.I / 2) * areaCauchyTransform a z‖ ≤ error.value z.re) := by
  obtain ⟨far, M, K, hM, hK, farClock, hQ, hcorrection⟩ :=
    exists_fullCoupledRate_correction_threshold_on_ready_cuts_clockWithin G Q clock
  obtain ⟨δ, hδ, hlim, hcommon⟩ :=
    exists_areaCauchyTransform_common_decay_modulus (-1) 1 0 M (by norm_num) hM.le
  refine ⟨far, K, ⟨δ, hδ, hlim⟩, hK, farClock, hQ, ?_⟩
  intro i ub hub hanchor hcutReady r hpr
  obtain ⟨hint, henv, hhol, hcont, hnorm, _⟩ := hcorrection i ub hub hanchor hcutReady r hpr
  refine ⟨hint, hhol, hcont, hnorm, ?_⟩
  intro z
  calc
    _ ≤ ‖areaCauchyTransform (zeroExtendedPathDefect
        (fullCoupledDomain (A.test i).geometry p ∩ {w : ℂ | ub < w.re})
        (fullCoupledRate G i r)) z‖ := by
      rw [norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      norm_num [norm_div]
    _ ≤ δ z.re := hcommon _ hint.aestronglyMeasurable (Eventually.of_forall henv) z


theorem exists_compatible_retained_corrections_on_ready_cuts_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ) (scaleError logError : VanishingModulus)
      (cutFloor : ℝ), 0 < K ∧ 0 ≤ cutFloor ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (ub : ℝ), cutFloor ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        ∀ r : Fin m, p ≤ r →
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | ub < z.re}
        (∀ z ∈ U, far.threshold.Ready (A.test i).path z.re) ∧
        AnalyticOnNhd ℂ (correctedFullCoupledRate G i ub r) U ∧
        AnalyticOnNhd ℂ (liftedFullCoupledLogarithm G i ub r) U ∧
        (∀ z ∈ U, Complex.exp (liftedFullCoupledLogarithm G i ub r z) =
          correctedFullCoupledRate G i ub r z) ∧
        (∀ z ∈ U, ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖ ≤
          scaleError.value z.re) ∧
        (∀ z ∈ U, ‖liftedFullCoupledLogarithm G i ub r z - fullRawLog G i r z‖ ≤
          logError.value z.re) ∧
        (∀ z, ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖ ≤
          K * Real.exp (-ub)) := by
  obtain ⟨rateFar, K, δ, hK, rateClock, hRateQ, hcorrection⟩ :=
    exists_fullCoupledRate_correction_common_error_on_ready_cuts_clockWithin G Q clock
  obtain ⟨ratioFar, D, hD, ratioClock, _, hratio⟩ :=
    exists_fullCoupledRate_exp_rawLog_ratio_decay_clockWithin G Q clock
  let base := combineCoupledFarThreshold rateFar ratioFar
  obtain ⟨far, farClock, hbase, hcontrol⟩ := exists_coupled_threshold_error_and_height_clockWithin base
    (clockValuesAtMost_combine rateClock ratioClock) zero_lt_one
  let ρ : ℝ → ℝ := fun u => D * Real.exp (-u) + δ.value u
  have hρ : ∀ u, 0 ≤ ρ u := fun u =>
    add_nonneg (mul_nonneg hD.le (Real.exp_pos _).le) (δ.nonnegative u)
  have hρlim : Tendsto ρ atTop (𝓝 0) := by
    simpa only [ρ, mul_zero, zero_add] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul D).add δ.tends_zero
  let logError : VanishingModulus := ⟨fun u => 2 * ρ u,
    fun u => mul_nonneg (by norm_num) (hρ u), by
      simpa only [mul_zero] using hρlim.const_mul 2⟩
  obtain ⟨smallStart, hsmallStart⟩ := eventually_atTop.mp
    (hρlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  refine ⟨far, K, δ, logError, max smallStart 0, hK, le_max_right _ _, farClock,
    fun i u h => hRateQ i u (combineCoupledFarThreshold_ready (hbase i u h)).1, ?_⟩
  intro i ub hub hanchor hcutReady r hpr
  let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
    {z : ℂ | ub < z.re}
  let V := fullCoupledDomain (A.test i).geometry p ∩ {z : ℂ | ub < z.re}
  let a := zeroExtendedPathDefect V (fullCoupledRate G i r)
  have hU : IsOpen U := (rootClipped_fullCoupledDomain_isOpen Q i).inter
    (isOpen_lt continuous_const Complex.continuous_re)
  have hUV : U ⊆ V := by
    rintro z ⟨⟨sign, hz⟩, hcut⟩
    exact ⟨⟨sign, (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hz⟩, hcut⟩
  have hready {z : ℂ} (hz : z ∈ U) : far.threshold.Ready (A.test i).path z.re :=
    hcutReady z.re hz.2.le
  have hρsmall {z : ℂ} (hz : z ∈ U) : ρ z.re ≤ 1 / 2 :=
    (hsmallStart z.re ((le_max_left _ _).trans (hub.trans hz.2.le))).le
  obtain ⟨_, hhol, _, hcutBound, herrorBound⟩ :=
    hcorrection i ub ((le_max_right _ _).trans hub) hanchor
      (fun u hu => (combineCoupledFarThreshold_ready (hbase i u (hcutReady u hu))).1) r hpr
  have hdifference (z : ℂ) :
      correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z =
        -((Complex.I / 2) * areaCauchyTransform a z) := by
    dsimp only [correctedFullCoupledRate, a, V]
    ring
  have herror (z : ℂ) :
      ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖ ≤ δ.value z.re := by
    rw [hdifference z, norm_neg]
    exact herrorBound z
  have hscale : DifferentiableOn ℂ (correctedFullCoupledRate G i ub r) U := hhol.mono hUV
  have hrelative (z : ℂ) (hz : z ∈ U) :
      ‖correctedFullCoupledRate G i ub r z / Complex.exp (fullRawLog G i r z) - 1‖ ≤
        ρ z.re := by
    obtain ⟨sign, hsign⟩ := hz.1
    have hpath := (A.test i).geometry.commonStart_lt_of_mem_coupledDomain
      ((rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hsign)
    have hden := one_le_norm_exp_fullRawLog G hpr hz.1
      (hcontrol i z.re (hready hz) hpath).1
    have heq : correctedFullCoupledRate G i ub r z / Complex.exp (fullRawLog G i r z) - 1 =
        (fullCoupledRate G i r z / Complex.exp (fullRawLog G i r z) - 1) +
          (correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z) /
            Complex.exp (fullRawLog G i r z) := by ring
    rw [heq]
    calc
      _ ≤ ‖fullCoupledRate G i r z / Complex.exp (fullRawLog G i r z) - 1‖ +
          ‖(correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z) /
            Complex.exp (fullRawLog G i r z)‖ := norm_add_le _ _
      _ ≤ D * Real.exp (-z.re) + δ.value z.re := add_le_add
        (hratio i r z hpr hz.1 (combineCoupledFarThreshold_ready (hbase i z.re (hready hz))).2)
        (by rw [norm_div]; exact (div_le_self (norm_nonneg _) hden).trans (herror z))
      _ = _ := rfl
  obtain ⟨_, hlog, hidentity, hlogBound⟩ := perturbedLogarithm_properties hU
    (((contDiffOn_fullRawLog Q i r).continuousOn).mono inter_subset_left) hscale
    (fun z hz => (hrelative z hz).trans (hρsmall hz))
  refine ⟨fun z hz => hready hz, hscale.analyticOnNhd hU, hlog, hidentity,
    fun z _ => herror z, ?_, ?_⟩
  · intro z hz
    exact (hlogBound z hz).trans (mul_le_mul_of_nonneg_left (hrelative z hz) (by norm_num))
  · intro z
    rw [hdifference z, norm_neg]
    exact hcutBound z


#print axioms exists_fullCoupledRate_correction_threshold_on_ready_cuts_clockWithin
#print axioms exists_fullCoupledRate_correction_common_error_on_ready_cuts_clockWithin
#print axioms exists_compatible_retained_corrections_on_ready_cuts_clockWithin

end Hilbert16.CleanRoom
