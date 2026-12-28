import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.TerminalCutoffClock
import Hilbert16.CleanRoom.Calculus.TerminalInnerComparisonClock
import Hilbert16.CleanRoom.Calculus.TerminalOuterCorrectionClock
import Hilbert16.CleanRoom.Calculus.TerminalOuterLogClock
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.BiasDomination
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CompatibleRates
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.LogLift
import Hilbert16.Separation.Pending.DominatedTerminalTraces
import Hilbert16.Separation.ProxyComparisons
import Hilbert16.Separation.ProxyCorrections
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TerminalBarrier
import Hilbert16.Separation.TerminalNegativity
import Hilbert16.Separation.VanishingMajorant
/-! # The inward bias on the common cut

The analytic corrections and the inward bias give negative side traces
using a numerical threshold that preserves the clock allowance.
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

theorem exists_terminal_coupled_barrier_control_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (error : VanishingModulus), ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i ub, 0 ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        ∀ sign z, z ∈ ((A.test i).geometry.room sign p).domain →
          far.threshold.Ready (A.test i).path z.re →
          (∀ r, p ≤ r → ContinuousAt (terminalCoupledRate G i sign ub r) z) ∧
          ContinuousAt (terminalCoupledLogarithm G i sign ub p) z ∧
          ContinuousAt (terminalCoupledBarrier G i sign ub
            (A.test i).geometry.sideWeight (A.test i).geometry.sidePower) z ∧
          Complex.exp (terminalCoupledLogarithm G i sign ub p z) =
            terminalCoupledRate G i sign ub p z ∧
          17 ≤ (terminalCoupledLogarithm G i sign ub p z).re ∧
          ‖terminalCoupledBarrier G i sign ub (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower z -
            ((A.test i).geometry.determination sign p).barrier p
              (A.test i).geometry.sideWeight (A.test i).geometry.sidePower z‖ ≤
            (2 + (A.test i).geometry.sideWeight * m) * error.value z.re ∧
          (terminalCoupledBarrier G i sign ub (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower z).re ≤
            ((A.test i).geometry.sideDefining sign p z).re +
              (A.test i).geometry.error.value z.re +
                (2 + (A.test i).geometry.sideWeight * m) * error.value z.re := by
  obtain ⟨base, _, error, _, baseClock, hQ, hcorrection⟩ :=
    exists_fullCoupledRate_correction_common_error_on_ready_cuts_clockWithin G Q clock
  obtain ⟨geometryFar, geometryClock, hbase, hgeometry⟩ :=
    exists_coupled_threshold_error_and_height_clockWithin base baseClock zero_lt_one
  obtain ⟨Uerror, herror⟩ := eventually_atTop.mp
    (error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨far, farClock, hheightFar, hfloor⟩ := exists_coupled_threshold_real_floor_clockWithin
    (enlargeCoupledFarThresholdClockFree geometryFar 19) (geometryClock.enlargeClockFree 19) Uerror
  refine ⟨far, error, farClock, fun i u h =>
    hQ i u (hbase i u (raiseComparisonThreshold_ready_base (hheightFar i u h))), ?_⟩
  intro i ub hub hanchor hcutReady sign z hz hready
  let B := (A.test i).geometry.determination sign p
  let c := fullCoupledRateCorrection G i ub
  have hpath := path_start_lt_of_band_mem (A.test i).geometry hz
  have hsmallError : error.value z.re ≤ 1 :=
    (herror z.re (hfloor i z.re hpath.le hready).le).le
  have hgeom := (hgeometry i z.re
    (raiseComparisonThreshold_ready_base (hheightFar i z.re hready))
    ((A.test i).geometry.commonStart_lt_of_mem_room hz)).1
  have hL : 18 ≤ (B.logarithm p z).re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have href := enlargeClockFree_level (hheightFar i z.re hready) he (by rw [hexpr]; trivial)
    rw [hexpr] at href
    change 19 ≤ (A.test i).path.referenceLog p z.re at href
    have hraw := (abs_le.mp ((A.test i).geometry.angular_real sign p p z le_rfl hz)).1
    dsimp only [B]
    linarith
  have hC (r : Fin m) (hr : p ≤ r) : Continuous (c r) ∧
      ∀ w, ‖c r w‖ ≤ error.value w.re := by
    obtain ⟨_, _, hcont, _, hbound⟩ := hcorrection i ub hub hanchor
      (fun u hu => hbase i u (raiseComparisonThreshold_ready_base
        (hheightFar i u (hcutReady u hu)))) r hr
    exact ⟨hcont, hbound⟩
  have hCsmall : ‖c p z‖ ≤ 1 := ((hC p le_rfl).2 z).trans hsmallError
  have hrelative : ‖c p z‖ / Real.exp (B.logarithm p z).re ≤ (1 : ℝ) / 2 := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (B.logarithm p z).re]
  obtain ⟨hidentity, hlift, _⟩ := scalePowerBarrier_subtractive_control
    (by linarith : 17 ≤ (B.logarithm p z).re)
    (A.test i).geometry.sidePower_lower (A.test i).geometry.sidePower_upper hCsmall
  have hliftOne : ‖subtractiveLogLift (B.logarithm p z) (c p z) - B.logarithm p z‖ ≤ 1 := by
    apply hlift.trans
    rw [div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (B.logarithm p z).re]
  have hlogLower : 17 ≤ (terminalCoupledLogarithm G i sign ub p z).re := by
    have hreal := (abs_le.mp ((Complex.abs_re_le_norm _).trans hliftOne)).1
    simp only [Complex.sub_re] at hreal
    change 17 ≤ (subtractiveLogLift (B.logarithm p z) (c p z)).re
    linarith
  have hBlog (r : Fin m) : ContinuousAt (B.logarithm r) z :=
    ((B.logarithm_smooth r).continuousOn z ((A.test i).geometry.domain_inside sign p hz)).continuousAt
      (B.domain_open.mem_nhds ((A.test i).geometry.domain_inside sign p hz))
  have hscale (r : Fin m) (hr : p ≤ r) : ContinuousAt (terminalCoupledRate G i sign ub r) z :=
    (hBlog r).cexp.sub (hC r hr).1.continuousAt
  have hlog : ContinuousAt (terminalCoupledLogarithm G i sign ub p) z :=
    continuousAt_subtractiveLogLift (hBlog p) (hC p le_rfl).1.continuousAt hrelative
  have hbarrier : ContinuousAt (terminalCoupledBarrier G i sign ub
      (A.test i).geometry.sideWeight (A.test i).geometry.sidePower) z := by
    have hslit : terminalCoupledLogarithm G i sign ub p z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
    have hden : ContinuousAt (fun w => Complex.exp
        (((A.test i).geometry.sidePower : ℂ) * Complex.log
          (terminalCoupledLogarithm G i sign ub p w))) z :=
      (continuousAt_const.mul (hlog.clog hslit)).cexp
    exact ((hscale p le_rfl).sub ((hscale p le_rfl).div hden (Complex.exp_ne_zero _))).sub
      (continuousAt_const.mul (tendsto_finsetSum _ fun r hr =>
        hscale r (Finset.mem_filter.mp hr).2.le))
  have hnorm := norm_terminalCoupledBarrier_sub_le G
    (A.test i).geometry.sideWeight_positive.le (A.test i).geometry.sidePower_lower
    (A.test i).geometry.sidePower_upper (error.nonnegative z.re) hsmallError
    (by linarith : 17 ≤ (B.logarithm p z).re) (fun r hr => (hC r hr).2 z)
  refine ⟨hscale, hlog, hbarrier, hidentity, hlogLower, hnorm, ?_⟩
  have htrace := (Complex.re_le_norm _).trans hnorm
  have hgeometryBound := (Complex.abs_re_le_norm _).trans
    ((A.test i).geometry.side_approximation sign p z hz)
  simp only [Complex.sub_re] at htrace hgeometryBound
  have hraw := (abs_le.mp hgeometryBound).1
  linarith


theorem exists_inward_coupled_proxy_corrections_with_global_bias_bounds_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (target : VanishingModulus)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (error : VanishingModulus)
      (bias : ℂ → ℂ) (cutFloor : ℝ), 0 ≤ cutFloor ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re} ∧
      Tendsto bias (comap Complex.re atTop) (𝓝 0) ∧
      (∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 → ‖bias z‖ ≤ 2 * (bias z).re) ∧
      (∀ z : ℂ, cutFloor ≤ z.re → ‖bias z‖ ≤ 1 ∧
        (|z.im| ≤ 1 → target.value z.re ≤ (bias z).re)) ∧
      ∀ i (ub : ℝ), cutFloor ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | ub < z.re}
        (∀ z ∈ U, far.threshold.Ready (A.test i).path z.re) ∧
        (∀ r : Fin m, p ≤ r → AnalyticOnNhd ℂ (inwardBiasedCoupledRate G i ub bias r) U) ∧
        (∀ r : Fin m, p ≤ r ∨ r.val + 1 = p.val →
          AnalyticOnNhd ℂ (inwardBiasedCoupledLogarithm G i ub bias r) U) ∧
        (∀ r z, p ≤ r → z ∈ U →
          Complex.exp (inwardBiasedCoupledLogarithm G i ub bias r z) =
            inwardBiasedCoupledRate G i ub bias r z) ∧
        (∀ r z, p ≤ r → z ∈ U →
          ‖inwardBiasedCoupledRate G i ub bias r z - fullCoupledRate G i r z‖ ≤
            error.value z.re) ∧
        (∀ r z, p ≤ r ∨ r.val + 1 = p.val → z ∈ U →
          ‖inwardBiasedCoupledLogarithm G i ub bias r z - fullRawLog G i r z‖ ≤
            error.value z.re) ∧
        (∀ z ∈ U, ‖bias z‖ ≤ 1 ∧ target.value z.re ≤ (bias z).re ∧
          17 ≤ (correctedCoupledLogarithm G i ub p z).re ∧
          16 ≤ (inwardBiasedCoupledLogarithm G i ub bias p z).re) ∧
        ∀ z ∈ U, ∀ W K : ℝ, 2 ≤ K → K ≤ 4 →
          ‖inwardBiasedCoupledBarrier G i ub bias W K z -
              correctedCoupledBarrier G i ub W K z + bias z‖ ≤ ‖bias z‖ / 8 ∧
          (inwardBiasedCoupledBarrier G i ub bias W K z).re ≤
            (correctedCoupledBarrier G i ub W K z).re - (3 / 4 : ℝ) * (bias z).re := by
  classical
  obtain ⟨base, _, oldError, oldFloor, _, hOldFloor, baseClock, hQ, hcorrection⟩ :=
    exists_coupled_proxy_corrections_on_ready_cuts_clockWithin G Q clock
  obtain ⟨bias, Umajorant, _, hbiasAnalytic, hbiasLimit, _, hbiasSector, hmajorant⟩ :=
    exists_holomorphic_vanishing_strip_sector_majorant target
  obtain ⟨biasError, Ubias, hbiasBound⟩ := exists_vertical_decay_modulus hbiasLimit
  obtain ⟨Uerror, herrorSmall⟩ := eventually_atTop.mp
    (oldError.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨geometryFar, geometryClock, hbase, hgeometry⟩ :=
    exists_coupled_threshold_error_and_height_clockWithin base baseClock zero_lt_one
  let far := enlargeCoupledFarThresholdClockFree geometryFar 19
  let cutFloor := max oldFloor (max Umajorant (max Ubias Uerror))
  let error : VanishingModulus :=
    ⟨fun u => oldError.value u + 2 * biasError.value u,
      fun u => add_nonneg (oldError.nonnegative u)
        (mul_nonneg (by norm_num) (biasError.nonnegative u)), by
      simpa only [mul_zero, add_zero] using
        oldError.tends_zero.add (biasError.tends_zero.const_mul 2)⟩
  have herrorOld (u : ℝ) : oldError.value u ≤ error.value u := by
    change oldError.value u ≤ oldError.value u + 2 * biasError.value u
    linarith [biasError.nonnegative u]
  have hglobal (z : ℂ) (hz : cutFloor ≤ z.re) : ‖bias z‖ ≤ 1 ∧
      (|z.im| ≤ 1 → target.value z.re ≤ (bias z).re) := by
    refine ⟨(hbiasBound z ((le_max_left Ubias Uerror).trans
      ((le_max_right Umajorant _).trans ((le_max_right oldFloor _).trans hz)))).2, ?_⟩
    exact hmajorant z ((le_max_left Umajorant _).trans ((le_max_right oldFloor _).trans hz))
  refine ⟨far, error, bias, cutFloor, hOldFloor.trans (le_max_left _ _), geometryClock.enlargeClockFree 19,
    fun i u h => hQ i u (hbase i u (raiseComparisonThreshold_ready_base h)),
    hbiasAnalytic, hbiasLimit, hbiasSector, hglobal, ?_⟩
  intro i ub hub hanchor hcutReady
  let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
    {z : ℂ | ub < z.re}
  obtain ⟨_, hscale, hlog, hidentity, hscaleError, hlogError, _⟩ :=
    hcorrection i ub ((le_max_left _ _).trans hub) hanchor
      (fun u hu => hbase i u (raiseComparisonThreshold_ready_base (hcutReady u hu)))
  have hU : IsOpen U := (rootClipped_fullCoupledDomain_isOpen Q i).inter
    (isOpen_lt continuous_const Complex.continuous_re)
  have hfloor {z : ℂ} (hz : z ∈ U) : cutFloor ≤ z.re := hub.trans hz.2.le
  have hpositive {z : ℂ} (hz : z ∈ U) : 0 ≤ z.re :=
    (hOldFloor.trans (le_max_left _ _)).trans (hfloor hz)
  have hbound {z : ℂ} (hz : z ∈ U) :
      ‖bias z‖ ≤ biasError.value z.re ∧ ‖bias z‖ ≤ 1 :=
    hbiasBound z ((le_max_left Ubias Uerror).trans
      ((le_max_right Umajorant _).trans ((le_max_right oldFloor _).trans (hfloor hz))))
  have hready {z : ℂ} (hz : z ∈ U) : far.threshold.Ready (A.test i).path z.re :=
    hcutReady z.re hz.2.le
  have hangular {z : ℂ} (hz : z ∈ U) :
      (A.test i).geometry.error.value z.re ≤ 1 ∧ |z.im| ≤ 1 := by
    obtain ⟨sign, hsign⟩ := hz.1
    have horiginal := (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hsign
    obtain ⟨herr, hheight⟩ := hgeometry i z.re
      (raiseComparisonThreshold_ready_base (hready hz))
      ((A.test i).geometry.commonStart_lt_of_mem_coupledDomain horiginal)
    obtain ⟨j, _, hband, _⟩ := horiginal
    exact ⟨herr, hheight sign j z rfl hband⟩
  have hlogLower {z : ℂ} (hz : z ∈ U) : 17 ≤ (correctedCoupledLogarithm G i ub p z).re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have href := enlargeClockFree_level (hready hz) he (by rw [hexpr]; trivial)
    rw [hexpr] at href
    change 19 ≤ (A.test i).path.referenceLog p z.re at href
    have hraw := fullRawLog_re_lower G le_rfl hz.1
    have hsmall : oldError.value z.re ≤ 1 :=
      (herrorSmall z.re ((le_max_right Ubias Uerror).trans
        ((le_max_right Umajorant _).trans ((le_max_right oldFloor _).trans (hfloor hz))))).le
    have hdiff := (Complex.abs_re_le_norm _).trans ((hlogError p z (Or.inl le_rfl) hz).trans hsmall)
    simp only [Complex.sub_re] at hdiff
    have hlow := (abs_le.mp hdiff).1
    linarith [(hangular hz).1]
  have hsmall {z : ℂ} (hz : z ∈ U) :
      ‖bias z‖ / Real.exp (correctedCoupledLogarithm G i ub p z).re ≤ (1 : ℝ) / 2 := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith [(hbound hz).2, Real.add_one_le_exp (correctedCoupledLogarithm G i ub p z).re,
      hlogLower hz]
  have hbiasOn : AnalyticOnNhd ℂ bias U := hbiasAnalytic.mono
    (fun z hz => by change -1 < z.re; linarith [hpositive hz])
  have hnewScale : AnalyticOnNhd ℂ (fun z => correctedFullCoupledRate G i ub p z - bias z) U :=
    (hscale p le_rfl).sub hbiasOn
  have hquotient {z : ℂ} (hz : z ∈ U) :
      (correctedFullCoupledRate G i ub p z - bias z) /
          Complex.exp (correctedCoupledLogarithm G i ub p z) =
        1 - bias z / Complex.exp (correctedCoupledLogarithm G i ub p z) := by
    rw [← hidentity p z le_rfl hz, sub_div, div_self (Complex.exp_ne_zero _)]
  have hrelative {z : ℂ} (hz : z ∈ U) :
      ‖(correctedFullCoupledRate G i ub p z - bias z) /
          Complex.exp (correctedCoupledLogarithm G i ub p z) - 1‖ ≤ (1 : ℝ) / 2 := by
    rw [hquotient hz]
    have heq : (1 : ℂ) - bias z / Complex.exp (correctedCoupledLogarithm G i ub p z) - 1 =
        -(bias z / Complex.exp (correctedCoupledLogarithm G i ub p z)) := by ring
    rw [heq, norm_neg, norm_div, Complex.norm_exp]
    exact hsmall hz
  have hliftEq : Set.EqOn
      (fun z => subtractiveLogLift (correctedCoupledLogarithm G i ub p z) (bias z))
      (perturbedLogarithm (correctedCoupledLogarithm G i ub p)
        (fun z => correctedFullCoupledRate G i ub p z - bias z)) U := by
    intro z hz
    simp only [subtractiveLogLift, perturbedLogarithm, hquotient hz]
  obtain ⟨_, hnewLog, _, _⟩ := perturbedLogarithm_properties hU
    (hlog p (Or.inl le_rfl)).continuousOn hnewScale.differentiableOn
    (fun z hz => hrelative hz)
  have hsubLog : AnalyticOnNhd ℂ
      (fun z => subtractiveLogLift (correctedCoupledLogarithm G i ub p z) (bias z)) U :=
    (hnewLog.differentiableOn.congr hliftEq).analyticOnNhd hU
  have hliftBound {z : ℂ} (hz : z ∈ U) :
      ‖subtractiveLogLift (correctedCoupledLogarithm G i ub p z) (bias z) -
        correctedCoupledLogarithm G i ub p z‖ ≤ 2 * biasError.value z.re := by
    apply (subtractiveLogLift_properties (hsmall hz)).2.trans
    calc
      _ ≤ 2 * ‖bias z‖ := div_le_self (by positivity)
        (by linarith [Real.add_one_le_exp (correctedCoupledLogarithm G i ub p z).re, hlogLower hz])
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbound hz).1 (by norm_num)
  refine ⟨fun z hz => hready hz, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    by_cases h : r = p
    · subst r
      simpa only [inwardBiasedCoupledRate, ite_true] using hnewScale
    · simpa only [inwardBiasedCoupledRate, ite_eq_right h] using hscale r hr
  · intro r hr
    by_cases h : r = p
    · subst r
      simpa only [inwardBiasedCoupledLogarithm, ite_true] using hsubLog
    · simpa only [inwardBiasedCoupledLogarithm, ite_eq_right h] using hlog r hr
  · intro r z hr hz
    by_cases h : r = p
    · subst r
      simp only [inwardBiasedCoupledLogarithm, inwardBiasedCoupledRate, ite_true]
      rw [(subtractiveLogLift_properties (hsmall hz)).1, hidentity p z le_rfl hz]
    · simpa only [inwardBiasedCoupledLogarithm, inwardBiasedCoupledRate, ite_eq_right h] using
        hidentity r z hr hz
  · intro r z hr hz
    by_cases h : r = p
    · subst r
      simp only [inwardBiasedCoupledRate, ite_true]
      have heq : correctedFullCoupledRate G i ub p z - bias z - fullCoupledRate G i p z =
          (correctedFullCoupledRate G i ub p z - fullCoupledRate G i p z) - bias z := by ring
      rw [heq]
      apply (norm_sub_le _ _).trans
      have ha := hscaleError p z le_rfl hz
      have hb := (hbound hz).1
      change _ ≤ oldError.value z.re + 2 * biasError.value z.re
      linarith [biasError.nonnegative z.re]
    · simpa only [inwardBiasedCoupledRate, ite_eq_right h] using
        (hscaleError r z hr hz).trans (herrorOld z.re)
  · intro r z hr hz
    by_cases h : r = p
    · subst r
      simp only [inwardBiasedCoupledLogarithm, ite_true]
      have heq : subtractiveLogLift (correctedCoupledLogarithm G i ub p z) (bias z) -
          fullRawLog G i p z =
          (subtractiveLogLift (correctedCoupledLogarithm G i ub p z) (bias z) -
            correctedCoupledLogarithm G i ub p z) +
          (correctedCoupledLogarithm G i ub p z - fullRawLog G i p z) := by ring
      rw [heq]
      exact (norm_add_le _ _).trans ((add_le_add (hliftBound hz)
        (hlogError p z (Or.inl le_rfl) hz)).trans_eq (by dsimp only [error]; ring))
    · simpa only [inwardBiasedCoupledLogarithm, ite_eq_right h] using
        (hlogError r z hr hz).trans (herrorOld z.re)
  · intro z hz
    refine ⟨(hbound hz).2, hmajorant z ?_ (hangular hz).2, hlogLower hz, ?_⟩
    · exact (le_max_left Umajorant _).trans ((le_max_right oldFloor _).trans (hfloor hz))
    · have hsmallLift := (subtractiveLogLift_properties (hsmall hz)).2
      have hone : ‖subtractiveLogLift (correctedCoupledLogarithm G i ub p z) (bias z) -
          correctedCoupledLogarithm G i ub p z‖ ≤ 1 := by
        apply hsmallLift.trans
        rw [div_le_one (Real.exp_pos _)]
        linarith [(hbound hz).2, Real.add_one_le_exp (correctedCoupledLogarithm G i ub p z).re,
          hlogLower hz]
      have hreal := (abs_le.mp ((Complex.abs_re_le_norm _).trans hone)).1
      simp only [Complex.sub_re] at hreal
      simp only [inwardBiasedCoupledLogarithm, ite_true]
      linarith [hlogLower hz]
  · intro z hz W K hK hKupper
    obtain ⟨_, _, hnorm, hreal⟩ := scalePowerBarrier_subtractive_decrease
      (hlogLower hz) hK hKupper (hbound hz).2
      (hbiasSector z (hpositive hz) (hangular hz).2)
    rw [hidentity p z le_rfl hz] at hnorm hreal
    have heq := inwardBiasedCoupledBarrier_sub G i ub bias W K z
    refine ⟨?_, ?_⟩
    · rw [heq]
      exact hnorm
    · have hRe := congrArg Complex.re heq
      simp only [Complex.sub_re] at hRe
      linarith


theorem exists_inward_coupled_corrections_with_negative_terminal_traces_clockWithin
    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (error : VanishingModulus)
      (bias : ℂ → ℂ) (cutFloor : ℝ), 0 ≤ cutFloor ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re} ∧
      Tendsto bias (comap Complex.re atTop) (𝓝 0) ∧
      (∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 → ‖bias z‖ ≤ 2 * (bias z).re) ∧
      (∀ z : ℂ, cutFloor ≤ z.re → ‖bias z‖ ≤ 1) ∧
      ∀ i (ub : ℝ), cutFloor ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | ub < z.re}
        (∀ z ∈ U, far.threshold.Ready (A.test i).path z.re) ∧
        (∀ r : Fin m, p ≤ r → AnalyticOnNhd ℂ (inwardBiasedCoupledRate G i ub bias r) U) ∧
        (∀ r : Fin m, p ≤ r ∨ r.val + 1 = p.val →
          AnalyticOnNhd ℂ (inwardBiasedCoupledLogarithm G i ub bias r) U) ∧
        (∀ r z, p ≤ r → z ∈ U →
          Complex.exp (inwardBiasedCoupledLogarithm G i ub bias r z) =
            inwardBiasedCoupledRate G i ub bias r z) ∧
        (∀ r z, p ≤ r → z ∈ U →
          ‖inwardBiasedCoupledRate G i ub bias r z - fullCoupledRate G i r z‖ ≤
            error.value z.re) ∧
        (∀ r z, p ≤ r ∨ r.val + 1 = p.val → z ∈ U →
          ‖inwardBiasedCoupledLogarithm G i ub bias r z - fullRawLog G i r z‖ ≤
            error.value z.re) ∧
        (∀ z ∈ U, 16 ≤ (inwardBiasedCoupledLogarithm G i ub bias p z).re) ∧
        ∀ sign u, (A.test i).geometry.commonStart < u → ub < u →
          let z := atHeight sign u (((A.test i).geometry.room sign p).side u)
          ContinuousAt (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias) z ∧
          (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias z).re ≤ -Real.exp (-u) ∧
          ∀ᶠ w in 𝓝[coupledDomain (rootClippedGeometry (A.test i).geometry) sign p] z,
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower w).re < 0 := by
  obtain ⟨terminalFar, terminalError, terminalClock, _, hterminal⟩ := exists_terminal_coupled_barrier_control_clockWithin G Q clock
  let D := 2 + |Q.sideWeight| * (m : ℝ)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let target : VanishingModulus :=
    ⟨fun u => 4 * (A.geometry_error.value u + D * terminalError.value u + Real.exp (-u)),
      fun u => mul_nonneg (by norm_num)
        (add_nonneg (add_nonneg (A.geometry_error.nonnegative u)
          (mul_nonneg hD (terminalError.nonnegative u))) (Real.exp_pos _).le), by
      simpa only [mul_zero, add_zero] using
        ((A.geometry_error.tends_zero.add (terminalError.tends_zero.const_mul D)).add
          Real.tendsto_exp_neg_atTop_nhds_zero).const_mul 4⟩
  obtain ⟨biasFar, error, bias, cutFloor, hfloor, biasClock, hQ, hbiasAnalytic, hbiasLimit,
      hbiasSector, hglobal, hcorrection⟩ :=
    exists_inward_coupled_proxy_corrections_with_global_bias_bounds_clockWithin G Q target clock
  obtain ⟨far, farClock, hbase, hgeometry⟩ := exists_coupled_threshold_error_and_height_clockWithin
    (combineCoupledFarThreshold biasFar terminalFar) (clockValuesAtMost_combine biasClock terminalClock) zero_lt_one
  have hbiasReady {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      biasFar.threshold.Ready (A.test i).path u :=
    (combineCoupledFarThreshold_ready (hbase i u h)).1
  have hterminalReady {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      terminalFar.threshold.Ready (A.test i).path u :=
    (combineCoupledFarThreshold_ready (hbase i u h)).2
  refine ⟨far, error, bias, cutFloor, hfloor, farClock, fun i u h => hQ i u (hbiasReady h),
    hbiasAnalytic, hbiasLimit, hbiasSector, fun z hz => (hglobal z hz).1, ?_⟩
  intro i ub hub hanchor hcutReady
  obtain ⟨_, hscale, hlog, hidentity, hscaleError, hlogError, hpoint, _⟩ :=
    hcorrection i ub hub hanchor (fun u hu => hbiasReady (hcutReady u hu))
  refine ⟨fun z hz => hcutReady z.re hz.2.le, hscale, hlog, hidentity, hscaleError,
    hlogError, fun z hz => (hpoint z hz).2.2.2, ?_⟩
  intro sign u hu hcut
  let z := atHeight sign u (((A.test i).geometry.room sign p).side u)
  have hzre : z.re = u := atHeight_re _ _ _
  have hroomStart : ((A.test i).geometry.room sign p).start < u := by
    rwa [(A.test i).geometry.common_start]
  have hz : z ∈ ((A.test i).geometry.room sign p).domain := side_height_mem_band _ hroomStart
  have hready : far.threshold.Ready (A.test i).path u := hcutReady u hcut.le
  have hpath : (A.test i).path.start < u :=
    (A.test i).geometry.path_start.trans_lt hu
  have him : |z.im| ≤ 1 := (hgeometry i u hready hu).2 sign p z hzre hz
  have hzfloor : cutFloor ≤ z.re := by rw [hzre]; exact hub.trans hcut.le
  have hzpositive : 0 ≤ z.re := hfloor.trans hzfloor
  have hbiasSmall := (hglobal z hzfloor).1
  have hbiasSectorZ := hbiasSector z hzpositive him
  have hbiasContinuous : ContinuousAt bias z :=
    (hbiasAnalytic z (by change -1 < z.re; linarith)).continuousAt
  obtain ⟨hterminalScale, hterminalLog, _, hterminalIdentity, hterminalLogLower, hnorm, _⟩ :=
    hterminal i ub (hfloor.trans hub) hanchor
      (fun v hv => hterminalReady (hcutReady v hv)) sign z hz
      (by rw [hzre]; exact hterminalReady hready)
  have htrace : (terminalCoupledBarrier G i sign ub (A.test i).geometry.sideWeight
      (A.test i).geometry.sidePower z).re ≤
      (A.test i).geometry.error.value u +
        (2 + (A.test i).geometry.sideWeight * m) * terminalError.value u :=
    terminalCoupledBarrier_side_le G hroomStart (by simpa only [hzre] using hnorm)
  have hcoefficient : 2 + (A.test i).geometry.sideWeight * (m : ℝ) ≤ D :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right
      ((Q.side_weight_bound i).trans (le_abs_self _)) (Nat.cast_nonneg _))
  have hcommon : (A.test i).geometry.error.value u +
      (2 + (A.test i).geometry.sideWeight * m) * terminalError.value u ≤
        A.geometry_error.value u + D * terminalError.value u :=
    add_le_add (A.geometry_error_bound i u
        (by rw [← hzre]; exact (A.test i).cut_le_re_of_mem_room hz))
      (mul_le_mul_of_nonneg_right hcoefficient (terminalError.nonnegative u))
  have hmajorant := (hglobal z hzfloor).2 him
  change 4 * (A.geometry_error.value z.re + D * terminalError.value z.re + Real.exp (-z.re)) ≤
    (bias z).re at hmajorant
  rw [hzre] at hmajorant
  have hdecrease := terminalInwardBarrier_decrease G (W := (A.test i).geometry.sideWeight)
    hterminalIdentity hterminalLogLower
    (A.test i).geometry.sidePower_lower (A.test i).geometry.sidePower_upper hbiasSmall hbiasSectorZ
  have hmargin : (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
      (A.test i).geometry.sidePower bias z).re ≤ -Real.exp (-u) := by
    have hnonnegative : 0 ≤ A.geometry_error.value u + D * terminalError.value u :=
      add_nonneg (A.geometry_error.nonnegative u) (mul_nonneg hD (terminalError.nonnegative u))
    linarith [Real.exp_pos (-u)]
  have hcontinuous := continuousAt_terminalInwardBarrier G
    (W := (A.test i).geometry.sideWeight) (K := (A.test i).geometry.sidePower)
    hterminalScale hterminalLog
    hbiasContinuous hterminalLogLower hbiasSmall
  have hnegative : (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
      (A.test i).geometry.sidePower bias z).re < 0 :=
    hmargin.trans_lt (neg_neg_of_pos (Real.exp_pos _))
  have hnegativeNear : ∀ᶠ w in 𝓝 z,
      (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
        (A.test i).geometry.sidePower bias w).re < 0 :=
    (Complex.continuous_re.continuousAt.comp hcontinuous).tendsto.eventually (gt_mem_nhds hnegative)
  refine ⟨hcontinuous, hmargin, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hnegativeNear,
    terminalInwardBarrier_germ_at_side Q i sign ub (A.test i).geometry.sideWeight
      (A.test i).geometry.sidePower bias hu] with w hw heq
  rwa [← heq]

theorem exists_inward_coupled_corrections_with_negative_terminal_traces_dominated_clockWithin
    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (error : VanishingModulus)
      (bias : ℂ → ℂ) (cutFloor : ℝ), 0 ≤ cutFloor ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re} ∧
      Tendsto bias (comap Complex.re atTop) (𝓝 0) ∧
      (∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 → ‖bias z‖ ≤ 2 * (bias z).re) ∧
      (∀ z : ℂ, cutFloor ≤ z.re → ‖bias z‖ ≤ 1) ∧
      BiasDominates Q far cutFloor bias ∧
      ∀ i (ub : ℝ), cutFloor ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | ub < z.re}
        (∀ z ∈ U, far.threshold.Ready (A.test i).path z.re) ∧
        (∀ r : Fin m, p ≤ r → AnalyticOnNhd ℂ (inwardBiasedCoupledRate G i ub bias r) U) ∧
        (∀ r : Fin m, p ≤ r ∨ r.val + 1 = p.val →
          AnalyticOnNhd ℂ (inwardBiasedCoupledLogarithm G i ub bias r) U) ∧
        (∀ r z, p ≤ r → z ∈ U →
          Complex.exp (inwardBiasedCoupledLogarithm G i ub bias r z) =
            inwardBiasedCoupledRate G i ub bias r z) ∧
        (∀ r z, p ≤ r → z ∈ U →
          ‖inwardBiasedCoupledRate G i ub bias r z - fullCoupledRate G i r z‖ ≤
            error.value z.re) ∧
        (∀ r z, p ≤ r ∨ r.val + 1 = p.val → z ∈ U →
          ‖inwardBiasedCoupledLogarithm G i ub bias r z - fullRawLog G i r z‖ ≤
            error.value z.re) ∧
        (∀ z ∈ U, 16 ≤ (inwardBiasedCoupledLogarithm G i ub bias p z).re) ∧
        ∀ sign u, (A.test i).geometry.commonStart < u → ub < u →
          let z := atHeight sign u (((A.test i).geometry.room sign p).side u)
          ContinuousAt (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias) z ∧
          (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias z).re ≤ -Real.exp (-u) ∧
          ∀ᶠ w in 𝓝[coupledDomain (rootClippedGeometry (A.test i).geometry) sign p] z,
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower w).re < 0 := by
  obtain ⟨terminalFar, terminalError, terminalClock, _, hterminal⟩ := exists_terminal_coupled_barrier_control_clockWithin G Q clock
  obtain ⟨cFar, _, scaleError, _, cFloor, _, hcFloor, correctionClock, _, hcompat⟩ :=
    exists_compatible_retained_corrections_on_ready_cuts_clockWithin G Q clock
  let D := 2 + |Q.sideWeight| * (m : ℝ)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let K₀ : ℝ := max 4 (nonfinalBiasDomination Q)
  have hK₀nonneg : 0 ≤ K₀ := by
    dsimp only [K₀]
    exact (by norm_num : (0 : ℝ) ≤ 4).trans (le_max_left _ _)
  have hfour_le : (4 : ℝ) ≤ K₀ := by
    dsimp only [K₀]
    exact le_max_left _ _
  let target : VanishingModulus :=
    ⟨fun u => K₀ * (A.geometry_error.value u + D * terminalError.value u +
        (m : ℝ) * scaleError.value u + Real.exp (-u)),
      fun u => mul_nonneg hK₀nonneg
        (add_nonneg (add_nonneg (add_nonneg (A.geometry_error.nonnegative u)
          (mul_nonneg hD (terminalError.nonnegative u)))
          (mul_nonneg (Nat.cast_nonneg m) (scaleError.nonnegative u)))
          (Real.exp_pos _).le), by
      simpa only [mul_zero, add_zero] using
        (((A.geometry_error.tends_zero.add (terminalError.tends_zero.const_mul D)).add
          (scaleError.tends_zero.const_mul (m : ℝ))).add
            Real.tendsto_exp_neg_atTop_nhds_zero).const_mul K₀⟩
  obtain ⟨biasFar, error, bias, biasFloor, _, biasClock, hQ, hbiasAnalytic, hbiasLimit,
      hbiasSector, hglobal, hcorrection⟩ :=
    exists_inward_coupled_proxy_corrections_with_global_bias_bounds_clockWithin G Q target clock
  obtain ⟨far, farClock, hbase, hgeometry⟩ := exists_coupled_threshold_error_and_height_clockWithin
    (combineCoupledFarThreshold cFar (combineCoupledFarThreshold biasFar terminalFar))
    (clockValuesAtMost_combine correctionClock (clockValuesAtMost_combine biasClock terminalClock)) zero_lt_one
  have hcReady {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      cFar.threshold.Ready (A.test i).path u :=
    (combineCoupledFarThreshold_ready (hbase i u h)).1
  have hrestReady {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      (combineCoupledFarThreshold biasFar terminalFar).threshold.Ready (A.test i).path u :=
    (combineCoupledFarThreshold_ready (hbase i u h)).2
  have hbiasReady {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      biasFar.threshold.Ready (A.test i).path u :=
    (combineCoupledFarThreshold_ready (hrestReady h)).1
  have hterminalReady {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      terminalFar.threshold.Ready (A.test i).path u :=
    (combineCoupledFarThreshold_ready (hrestReady h)).2
  let cutFloor := max cFloor biasFloor
  have hcutFloor : 0 ≤ cutFloor := hcFloor.trans (le_max_left _ _)
  have hdominates : BiasDominates Q far cutFloor bias := by
    intro i ub hub hanchor hready z hz
    have hcUb : cFloor ≤ ub := (le_max_left _ _).trans hub
    obtain ⟨_, _, _, _, _, _, hpoint, _⟩ :=
      hcorrection i ub ((le_max_right cFloor biasFloor).trans hub) hanchor
        (fun u hu => hbiasReady (hready u hu))
    have htarget : target.value z.re ≤ (bias z).re := (hpoint z hz).2.1
    have hsumLe : ∑ r ∈ Finset.univ.filter (p ≤ ·),
        ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖ ≤
        (m : ℝ) * scaleError.value z.re := by
      calc
        _ ≤ ∑ r ∈ Finset.univ.filter (p ≤ ·), scaleError.value z.re :=
          Finset.sum_le_sum fun r hr => by
            obtain ⟨_, _, _, _, hrate, _, _⟩ :=
              hcompat i ub hcUb hanchor (fun u hu => hcReady (hready u hu)) r
                (Finset.mem_filter.mp hr).2
            exact hrate z hz
        _ ≤ ∑ _r : Fin m, scaleError.value z.re :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => scaleError.nonnegative _)
        _ = _ := by simp
    have hgeom : (A.test i).geometry.error.value z.re ≤ A.geometry_error.value z.re :=
      A.geometry_error_bound i z.re (by
        obtain ⟨sign, j, _, hband, _⟩ := hz.1
        exact (A.test i).cut_le_re_of_mem_room (rootClippedRoom_domain_subset _ sign j hband))
    have hpack : (A.test i).geometry.error.value z.re +
        ∑ r ∈ Finset.univ.filter (p ≤ ·),
          ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖ ≤
        A.geometry_error.value z.re + D * terminalError.value z.re +
          (m : ℝ) * scaleError.value z.re + Real.exp (-z.re) := by
      linarith [hgeom, hsumLe, mul_nonneg hD (terminalError.nonnegative z.re),
        (Real.exp_pos (-z.re)).le]
    have hleft : 0 ≤ (A.test i).geometry.error.value z.re +
        ∑ r ∈ Finset.univ.filter (p ≤ ·),
          ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖ :=
      add_nonneg ((A.test i).geometry.error.nonnegative z.re)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    calc
      nonfinalBiasDomination Q * ((A.test i).geometry.error.value z.re +
          ∑ r ∈ Finset.univ.filter (p ≤ ·),
            ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖)
        ≤ K₀ * ((A.test i).geometry.error.value z.re +
          ∑ r ∈ Finset.univ.filter (p ≤ ·),
            ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖) :=
          mul_le_mul_of_nonneg_right (by dsimp only [K₀]; exact le_max_right _ _) hleft
      _ ≤ K₀ * (A.geometry_error.value z.re + D * terminalError.value z.re +
          (m : ℝ) * scaleError.value z.re + Real.exp (-z.re)) :=
          mul_le_mul_of_nonneg_left hpack hK₀nonneg
      _ = target.value z.re := rfl
      _ ≤ (bias z).re := htarget
  refine ⟨far, error, bias, cutFloor, hcutFloor, farClock, fun i u h => hQ i u (hbiasReady h),
    hbiasAnalytic, hbiasLimit, hbiasSector,
    fun z hz => (hglobal z ((le_max_right cFloor biasFloor).trans hz)).1, hdominates, ?_⟩
  intro i ub hub hanchor hcutReady
  obtain ⟨_, hscale, hlog, hidentity, hscaleError, hlogError, hpoint, _⟩ :=
    hcorrection i ub ((le_max_right cFloor biasFloor).trans hub) hanchor
      (fun u hu => hbiasReady (hcutReady u hu))
  refine ⟨fun z hz => hcutReady z.re hz.2.le, hscale, hlog, hidentity, hscaleError,
    hlogError, fun z hz => (hpoint z hz).2.2.2, ?_⟩
  intro sign u hu hcut
  let z := atHeight sign u (((A.test i).geometry.room sign p).side u)
  have hzre : z.re = u := atHeight_re _ _ _
  have hroomStart : ((A.test i).geometry.room sign p).start < u := by
    rwa [(A.test i).geometry.common_start]
  have hz : z ∈ ((A.test i).geometry.room sign p).domain := side_height_mem_band _ hroomStart
  have hready : far.threshold.Ready (A.test i).path u := hcutReady u hcut.le
  have him : |z.im| ≤ 1 := (hgeometry i u hready hu).2 sign p z hzre hz
  have hzfloor : cutFloor ≤ z.re := by rw [hzre]; exact hub.trans hcut.le
  have hzpositive : 0 ≤ z.re := hcutFloor.trans hzfloor
  have hbiasFloorZ : biasFloor ≤ z.re := (le_max_right cFloor biasFloor).trans hzfloor
  have hbiasSmall := (hglobal z hbiasFloorZ).1
  have hbiasSectorZ := hbiasSector z hzpositive him
  have hbiasContinuous : ContinuousAt bias z :=
    (hbiasAnalytic z (by change -1 < z.re; linarith)).continuousAt
  obtain ⟨hterminalScale, hterminalLog, _, hterminalIdentity, hterminalLogLower, hnorm, _⟩ :=
    hterminal i ub (hcutFloor.trans hub) hanchor
      (fun v hv => hterminalReady (hcutReady v hv)) sign z hz
      (by rw [hzre]; exact hterminalReady hready)
  have htrace : (terminalCoupledBarrier G i sign ub (A.test i).geometry.sideWeight
      (A.test i).geometry.sidePower z).re ≤
      (A.test i).geometry.error.value u +
        (2 + (A.test i).geometry.sideWeight * m) * terminalError.value u :=
    terminalCoupledBarrier_side_le G hroomStart (by simpa only [hzre] using hnorm)
  have hcoefficient : 2 + (A.test i).geometry.sideWeight * (m : ℝ) ≤ D :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right
      ((Q.side_weight_bound i).trans (le_abs_self _)) (Nat.cast_nonneg _))
  have hcommon : (A.test i).geometry.error.value u +
      (2 + (A.test i).geometry.sideWeight * m) * terminalError.value u ≤
        A.geometry_error.value u + D * terminalError.value u :=
    add_le_add (A.geometry_error_bound i u (hzre ▸ (A.test i).cut_le_re_of_mem_room hz))
      (mul_le_mul_of_nonneg_right hcoefficient (terminalError.nonnegative u))
  have hmajorant : 4 * (A.geometry_error.value u + D * terminalError.value u + Real.exp (-u)) ≤
      (bias z).re := by
    have htargetU := (hglobal z hbiasFloorZ).2 him
    rw [hzre] at htargetU
    have hvalue : target.value u =
        K₀ * (A.geometry_error.value u + D * terminalError.value u +
          (m : ℝ) * scaleError.value u + Real.exp (-u)) := rfl
    rw [hvalue] at htargetU
    have hstep : A.geometry_error.value u + D * terminalError.value u + Real.exp (-u) ≤
        A.geometry_error.value u + D * terminalError.value u +
          (m : ℝ) * scaleError.value u + Real.exp (-u) := by
      linarith [mul_nonneg (Nat.cast_nonneg m) (scaleError.nonnegative u)]
    have hsmall : 0 ≤ A.geometry_error.value u + D * terminalError.value u + Real.exp (-u) :=
      add_nonneg (add_nonneg (A.geometry_error.nonnegative u)
        (mul_nonneg hD (terminalError.nonnegative u))) (Real.exp_pos _).le
    exact ((mul_le_mul_of_nonneg_right hfour_le hsmall).trans
      (mul_le_mul_of_nonneg_left hstep hK₀nonneg)).trans htargetU
  have hdecrease := terminalInwardBarrier_decrease G (W := (A.test i).geometry.sideWeight)
    hterminalIdentity hterminalLogLower
    (A.test i).geometry.sidePower_lower (A.test i).geometry.sidePower_upper hbiasSmall hbiasSectorZ
  have hmargin : (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
      (A.test i).geometry.sidePower bias z).re ≤ -Real.exp (-u) := by
    have hnonnegative : 0 ≤ A.geometry_error.value u + D * terminalError.value u :=
      add_nonneg (A.geometry_error.nonnegative u) (mul_nonneg hD (terminalError.nonnegative u))
    linarith [Real.exp_pos (-u)]
  have hcontinuous := continuousAt_terminalInwardBarrier G
    (W := (A.test i).geometry.sideWeight) (K := (A.test i).geometry.sidePower)
    hterminalScale hterminalLog
    hbiasContinuous hterminalLogLower hbiasSmall
  have hnegative : (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
      (A.test i).geometry.sidePower bias z).re < 0 :=
    hmargin.trans_lt (neg_neg_of_pos (Real.exp_pos _))
  have hnegativeNear : ∀ᶠ w in 𝓝 z,
      (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
        (A.test i).geometry.sidePower bias w).re < 0 :=
    (Complex.continuous_re.continuousAt.comp hcontinuous).tendsto.eventually (gt_mem_nhds hnegative)
  refine ⟨hcontinuous, hmargin, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hnegativeNear,
    terminalInwardBarrier_germ_at_side Q i sign ub (A.test i).geometry.sideWeight
      (A.test i).geometry.sidePower bias hu] with w hw heq
  rwa [← heq]

#print axioms exists_terminal_coupled_barrier_control_clockWithin
#print axioms exists_inward_coupled_proxy_corrections_with_global_bias_bounds_clockWithin
#print axioms exists_inward_coupled_corrections_with_negative_terminal_traces_clockWithin
#print axioms exists_inward_coupled_corrections_with_negative_terminal_traces_dominated_clockWithin

end Hilbert16.CleanRoom
