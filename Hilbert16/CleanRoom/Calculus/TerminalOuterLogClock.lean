import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TerminalCutoffClock
import Hilbert16.CleanRoom.Calculus.TerminalInnerBackgroundClock
import Hilbert16.CleanRoom.Calculus.TerminalInnerComparisonClock
import Hilbert16.CleanRoom.Calculus.TerminalOuterCorrectionClock
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CompatibleRates
import Hilbert16.Separation.CoupledRegions
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.Envelope
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.ProxyCorrections
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RawLogarithms
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.UniformDecay
/-! # Outer logarithms and the preceding logarithm

The logarithm preceding the outer level is corrected on the same
window as the retained rates. Its numerical gates keep the same clock allowance.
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

theorem exists_rawLateralLog_defect_decay_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (r : Fin m) z, p.val ≤ r.val + 1 →
        z ∈ coupledDomain (A.test i).geometry sign p →
        (A.test i).workingAnchor - R.backstep ≤ z.re → far.threshold.Ready (A.test i).path z.re →
        ‖pathDefect (rawLateralLog G i sign r) z‖ ≤ K * Real.exp (-z.re) := by
  obtain ⟨band, K, hK, bandClock, hbase, hband⟩ :=
    exists_inward_band_defect_decay_threshold_at_clockWithin G (Hilbert16.Separation.CoupledQuantitativeControl.innerProxyInputs Q) p clock
  obtain ⟨comparison, D, hD, comparisonClock, _, hcomparison⟩ :=
    exists_adjacent_band_join_estimate_at_clockWithin G (Hilbert16.Separation.CoupledQuantitativeControl.innerProxyInputs Q) p clock
  let combined := combineCoupledFarThreshold band comparison
  obtain ⟨far, farClock, hfar, hdamping⟩ :=
    exists_join_damping_threshold_at_clockWithin G (Hilbert16.Separation.CoupledQuantitativeControl.innerProxyInputs Q) p combined hD.le clock
      (clockValuesAtMost_combine bandClock comparisonClock)
  let total := 2 * K + 4 * G.bounds.constant
  have htotal : 0 < total := by dsimp only [total]; linarith [G.bounds.constant_positive]
  refine ⟨far, total, htotal, farClock,
    fun i u h => hbase i u (combineCoupledFarThreshold_ready (hfar i u h)).1, ?_⟩
  intro i sign r z hpr hd hanchor hready
  obtain ⟨hbandReady, hcomparisonReady⟩ := combineCoupledFarThreshold_ready (hfar i z.re hready)
  have hQready := hbase i z.re hbandReady
  rcases (G.packet i sign).cover z hd with ⟨j, hjp, hz⟩ | ⟨j, hj, hz⟩
  · rw [pathDefect_rawLateralLog_on_closed_piece G hjp hz r]
    have hcurrent := (hband i sign j r r z hz.1
      (coupledClosedInterior_below_own_side (A.test i).geometry hjp hz hd).le
      hjp hpr le_rfl hanchor hbandReady).1
    exact hcurrent.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [total]; linarith [G.bounds.constant_positive]) (Real.exp_pos _).le)
  · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
    let next : Fin m := ⟨j.val + 1, hjnext⟩
    obtain ⟨hnextBand, hownSide, hnextSide⟩ := collar_inward_next (A.test i).geometry hjnext hz
    have hnextp : next ≤ p := by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj
    have hDa := (hband i sign j r r z hz.1 hownSide.le hj.le hpr le_rfl hanchor hbandReady).1
    have hDb := (hband i sign next r r z hnextBand hnextSide.le hnextp hpr le_rfl hanchor hbandReady).1
    have hgap := (hcomparison i sign j hj r z hz hpr hcomparisonReady).1
    have hcutoff := join_cutoff_defect_le Q hj hz hQready
    have hproduct : ‖((A.test i).geometry.determination sign next).logarithm r z -
        ((A.test i).geometry.determination sign j).logarithm r z‖ *
        ‖pathDefect ((G.packet i sign).joinRule j hj).value z‖ ≤
        4 * G.bounds.constant * Real.exp (-z.re) := by
      calc
        _ = ‖((A.test i).geometry.determination sign j).logarithm r z -
              ((A.test i).geometry.determination sign next).logarithm r z‖ *
            ‖pathDefect ((G.packet i sign).joinRule j hj).value z‖ := by rw [norm_sub_rev]
        _ ≤ (G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
              G.bounds.joinPrecision * (A.test i).path.joinCost j z.re)) *
            (2 * Real.exp (Q.cutoffLoss.value z.re * (A.test i).path.joinCost j z.re)) :=
          mul_le_mul hgap hcutoff (norm_nonneg _)
            (mul_nonneg G.bounds.constant_positive.le (Real.exp_pos _).le)
        _ = (2 * G.bounds.constant) * Real.exp (D * (A.test i).path.referenceLog p z.re -
              G.bounds.joinPrecision * (A.test i).path.joinCost j z.re +
                Q.cutoffLoss.value z.re * (A.test i).path.joinCost j z.re) := by
          rw [Real.exp_add]
          ring
        _ ≤ (2 * G.bounds.constant) * (2 * Real.exp (-z.re)) :=
          mul_le_mul_of_nonneg_left (hdamping i j z.re hj.le hready
            ((A.test i).geometry.commonStart_lt_of_mem_room hz.1))
            (mul_nonneg (by norm_num) G.bounds.constant_positive.le)
        _ = _ := by ring
    have hχ : DifferentiableAt ℝ ((G.packet i sign).joinRule j hj).value z :=
      (Q.join_cutoff_smooth i sign j hj z hz).differentiableAt (by norm_num)
    have ha := band_logarithm_differentiableAt (A.test i).geometry hz.1 r
    have hb := band_logarithm_differentiableAt (A.test i).geometry hnextBand r
    obtain ⟨hχ0, hχ1⟩ := join_cutoff_norms G hj hz
    rw [pathDefect_congr (rawLateralLog_eventuallyEq_on_collar G hj hz r)]
    exact (norm_pathDefect_interpolation_le hχ ha hb hχ0 hχ1 hDa hDb hproduct).trans_eq
      (by dsimp only [total]; ring)

theorem exists_fullRawLog_defect_decay_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (r : Fin m) z, p.val ≤ r.val + 1 →
        z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p →
        (A.test i).workingAnchor - R.backstep ≤ z.re →
        far.threshold.Ready (A.test i).path z.re →
        ‖pathDefect (fullRawLog G i r) z‖ ≤ K * Real.exp (-z.re) := by
  obtain ⟨far, K, hK, farClock, hQ, hbound⟩ := exists_rawLateralLog_defect_decay_clockWithin G Q clock
  refine ⟨far, K, hK, farClock, hQ, ?_⟩
  rintro i r z hpr ⟨sign, hz⟩ hanchor hready
  rw [pathDefect_fullRawLog Q hz r]
  exact hbound i sign r z hpr
    ((rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hz) hanchor hready

theorem exists_fullRawLog_correction_threshold_on_ready_cuts_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (M K : ℝ), 0 < M ∧ 0 < K ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (ub : ℝ), 0 ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        ∀ r : Fin m, p.val ≤ r.val + 1 →
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | ub < z.re}
        let a := zeroExtendedPathDefect U (fullRawLog G i r)
        Integrable a ∧
        (∀ z, ‖a z‖ ≤ M * stripSourceEnvelope (-1) 1 0 z) ∧
        DifferentiableOn ℂ (fun z => fullRawLog G i r z -
          (Complex.I / 2) * areaCauchyTransform a z) U ∧
        Continuous (fun z => (Complex.I / 2) * areaCauchyTransform a z) ∧
        (∀ z, ‖(Complex.I / 2) * areaCauchyTransform a z‖ ≤ K * Real.exp (-ub)) ∧
        Tendsto (fun z => (Complex.I / 2) * areaCauchyTransform a z)
          (comap Complex.re atTop) (𝓝 0) := by
  obtain ⟨logFar, M, hM, logClock, hQ, hdecay⟩ := exists_fullRawLog_defect_decay_clockWithin G Q clock
  obtain ⟨far, farClock, hbase, hcontrol⟩ :=
    exists_coupled_threshold_error_and_height_clockWithin logFar logClock zero_lt_one
  obtain ⟨C₀, hC₀, hcorrection⟩ := exists_zeroExtendedPathDefect_correction_bound
  let K := C₀ * 3 * M
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨far, M, K, hM, hK, farClock, fun i u h => hQ i u (hbase i u h), ?_⟩
  intro i ub hub hanchor hcutReady r hpr
  let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
    {z : ℂ | ub < z.re}
  have hU : IsOpen U :=
    (rootClipped_fullCoupledDomain_isOpen Q i).inter
      (isOpen_lt continuous_const Complex.continuous_re)
  have hready {z : ℂ} (hz : z ∈ U) : far.threshold.Ready (A.test i).path z.re :=
    hcutReady z.re hz.2.le
  have hstrip : ∀ z ∈ U, ub < z.re ∧ z.im ∈ Icc (-1 : ℝ) 1 := by
    intro z hz
    obtain ⟨sign, hsign⟩ := hz.1
    obtain ⟨j, _, hband, _⟩ :=
      (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hsign
    have hpath := path_start_lt_of_band_mem (A.test i).geometry hband
    have him := (hcontrol i z.re (hready hz) ((A.test i).geometry.commonStart_lt_of_mem_room hband)).2 sign j z rfl hband
    exact ⟨hz.2, abs_le.mp him⟩
  have hbound : ∀ z ∈ U, ‖pathDefect (fullRawLog G i r) z‖ ≤ M * Real.exp (-z.re) := by
    intro z hz
    exact hdecay i r z hpr hz.1 (hanchor.trans hz.2.le) (hbase i z.re (hready hz))
  obtain ⟨hint, hhol, hcont, hnorm, hlim⟩ := hcorrection U (fullRawLog G i r)
    (-1) 1 ub M hU ((contDiffOn_fullRawLog Q i r).mono inter_subset_left)
    (by norm_num) hM.le hstrip hbound
  refine ⟨hint, ?_, hhol, hcont, ?_, hlim⟩
  · apply norm_zeroExtendedPathDefect_le hM.le _ hbound
    intro z hz
    exact ⟨hub.trans_lt hz.2, (hstrip z hz).2⟩
  · intro z
    simpa only [show (1 + ((1 : ℝ) - -1)) = 3 by norm_num, K] using hnorm z


theorem exists_fullRawLog_correction_common_error_on_ready_cuts_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (M K : ℝ) (error : VanishingModulus), 0 < M ∧ 0 < K ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (ub : ℝ), 0 ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        ∀ r : Fin m, p.val ≤ r.val + 1 →
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | ub < z.re}
        let a := zeroExtendedPathDefect U (fullRawLog G i r)
        Integrable a ∧
        (∀ z, ‖a z‖ ≤ M * stripSourceEnvelope (-1) 1 0 z) ∧
        AnalyticOnNhd ℂ (fun z => fullRawLog G i r z -
          (Complex.I / 2) * areaCauchyTransform a z) U ∧
        Continuous (fun z => (Complex.I / 2) * areaCauchyTransform a z) ∧
        (∀ z, ‖(Complex.I / 2) * areaCauchyTransform a z‖ ≤ K * Real.exp (-ub)) ∧
        (∀ z, ‖(Complex.I / 2) * areaCauchyTransform a z‖ ≤ error.value z.re) ∧
        Tendsto (fun z => (Complex.I / 2) * areaCauchyTransform a z)
          (comap Complex.re atTop) (𝓝 0) := by
  obtain ⟨far, M, K, hM, hK, farClock, hQ, hcorrection⟩ :=
    exists_fullRawLog_correction_threshold_on_ready_cuts_clockWithin G Q clock
  obtain ⟨δ, hδ, hlim, hcommon⟩ :=
    exists_areaCauchyTransform_common_decay_modulus (-1) 1 0 M (by norm_num) hM.le
  refine ⟨far, M, K, ⟨δ, hδ, hlim⟩, hM, hK, farClock, hQ, ?_⟩
  intro i ub hub hanchor hcutReady r hpr
  obtain ⟨hint, henv, hhol, hcont, hnorm, htendsto⟩ :=
    hcorrection i ub hub hanchor hcutReady r hpr
  have hU : IsOpen (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
      {z : ℂ | ub < z.re}) :=
    (rootClipped_fullCoupledDomain_isOpen Q i).inter
      (isOpen_lt continuous_const Complex.continuous_re)
  refine ⟨hint, henv, hhol.analyticOnNhd hU, hcont, hnorm, ?_, htendsto⟩
  intro z
  calc
    _ ≤ ‖areaCauchyTransform (zeroExtendedPathDefect
        (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {w : ℂ | ub < w.re}) (fullRawLog G i r)) z‖ := by
      rw [norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      norm_num [norm_div]
    _ ≤ δ z.re := hcommon _ hint.aestronglyMeasurable (Eventually.of_forall henv) z


theorem exists_coupled_proxy_corrections_on_ready_cuts_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ) (error : VanishingModulus)
      (cutFloor : ℝ), 0 < K ∧ 0 ≤ cutFloor ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (ub : ℝ), cutFloor ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | ub < z.re}
        (∀ z ∈ U, far.threshold.Ready (A.test i).path z.re) ∧
        (∀ r : Fin m, p ≤ r → AnalyticOnNhd ℂ (correctedFullCoupledRate G i ub r) U) ∧
        (∀ r : Fin m, p ≤ r ∨ r.val + 1 = p.val →
          AnalyticOnNhd ℂ (correctedCoupledLogarithm G i ub r) U) ∧
        (∀ r z, p ≤ r → z ∈ U → Complex.exp (correctedCoupledLogarithm G i ub r z) =
          correctedFullCoupledRate G i ub r z) ∧
        (∀ r z, p ≤ r → z ∈ U →
          ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖ ≤ error.value z.re) ∧
        (∀ r z, p ≤ r ∨ r.val + 1 = p.val → z ∈ U →
          ‖correctedCoupledLogarithm G i ub r z - fullRawLog G i r z‖ ≤ error.value z.re) ∧
        (∀ r z, p ≤ r →
          ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖ ≤
            K * Real.exp (-ub)) := by
  obtain ⟨retainedFar, K, scaleError, logError, cutFloor, hK, hcutFloor, retainedClock, hQ, hretained⟩ :=
    exists_compatible_retained_corrections_on_ready_cuts_clockWithin G Q clock
  obtain ⟨precedingFar, _, _, precedingError, _, _, precedingClock, _, hpreceding⟩ :=
    exists_fullRawLog_correction_common_error_on_ready_cuts_clockWithin G Q clock
  let far := combineCoupledFarThreshold retainedFar precedingFar
  let error : VanishingModulus :=
    ⟨fun u => scaleError.value u + logError.value u + precedingError.value u,
      fun u => add_nonneg (add_nonneg (scaleError.nonnegative u) (logError.nonnegative u))
        (precedingError.nonnegative u), by
      simpa only [add_zero] using
        (scaleError.tends_zero.add logError.tends_zero).add precedingError.tends_zero⟩
  have hscaleError (u : ℝ) : scaleError.value u ≤ error.value u := by
    change scaleError.value u ≤ scaleError.value u + logError.value u + precedingError.value u
    linarith [logError.nonnegative u, precedingError.nonnegative u]
  have hlogError (u : ℝ) : logError.value u ≤ error.value u := by
    change logError.value u ≤ scaleError.value u + logError.value u + precedingError.value u
    linarith [scaleError.nonnegative u, precedingError.nonnegative u]
  have hprecedingError (u : ℝ) : precedingError.value u ≤ error.value u := by
    change precedingError.value u ≤ scaleError.value u + logError.value u + precedingError.value u
    linarith [scaleError.nonnegative u, logError.nonnegative u]
  refine ⟨far, K, error, cutFloor, hK, hcutFloor, clockValuesAtMost_combine retainedClock precedingClock,
    fun i u h => hQ i u (combineCoupledFarThreshold_ready h).1, ?_⟩
  intro i ub hub hanchor hcutReady
  let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
    {z : ℂ | ub < z.re}
  have hretainedOn := hretained i ub hub hanchor
    (fun u hu => (combineCoupledFarThreshold_ready (hcutReady u hu)).1)
  have hprecedingOn (r : Fin m) (hr : r.val + 1 = p.val) :
      AnalyticOnNhd ℂ (correctedFullRawLog G i ub r) U ∧
        ∀ z, ‖correctedFullRawLog G i ub r z - fullRawLog G i r z‖ ≤
          precedingError.value z.re := by
    obtain ⟨_, _, hhol, _, _, hbound, _⟩ :=
      hpreceding i ub (hcutFloor.trans hub) hanchor
        (fun u hu => (combineCoupledFarThreshold_ready (hcutReady u hu)).2) r (by omega)
    refine ⟨hhol, ?_⟩
    intro z
    have heq : correctedFullRawLog G i ub r z - fullRawLog G i r z =
        -((Complex.I / 2) * areaCauchyTransform
          (zeroExtendedPathDefect U (fullRawLog G i r)) z) := by
      dsimp only [correctedFullRawLog, U]
      ring
    rw [heq, norm_neg]
    exact hbound z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hcutReady z.re hz.2.le
  · intro r hr
    obtain ⟨_, hscale, _, _, _, _, _⟩ := hretainedOn r hr
    exact hscale
  · intro r hr
    by_cases hpr : p ≤ r
    · rw [correctedCoupledLogarithm, ite_eq_left hpr]
      obtain ⟨_, _, hlog, _, _, _, _⟩ := hretainedOn r hpr
      exact hlog
    · rw [correctedCoupledLogarithm, ite_eq_right hpr]
      exact (hprecedingOn r (hr.resolve_left hpr)).1
  · intro r z hr hz
    rw [correctedCoupledLogarithm, ite_eq_left hr]
    obtain ⟨_, _, _, hidentity, _, _, _⟩ := hretainedOn r hr
    exact hidentity z hz
  · intro r z hr hz
    obtain ⟨_, _, _, _, hscale, _, _⟩ := hretainedOn r hr
    exact (hscale z hz).trans (hscaleError z.re)
  · intro r z hr hz
    by_cases hpr : p ≤ r
    · rw [correctedCoupledLogarithm, ite_eq_left hpr]
      obtain ⟨_, _, _, _, _, hlog, _⟩ := hretainedOn r hpr
      exact (hlog z hz).trans (hlogError z.re)
    · rw [correctedCoupledLogarithm, ite_eq_right hpr]
      exact ((hprecedingOn r (hr.resolve_left hpr)).2 z).trans (hprecedingError z.re)
  · intro r z hr
    obtain ⟨_, _, _, _, _, _, hcut⟩ := hretainedOn r hr
    exact hcut z


#print axioms exists_rawLateralLog_defect_decay_clockWithin
#print axioms exists_fullRawLog_defect_decay_clockWithin
#print axioms exists_fullRawLog_correction_threshold_on_ready_cuts_clockWithin
#print axioms exists_fullRawLog_correction_common_error_on_ready_cuts_clockWithin
#print axioms exists_coupled_proxy_corrections_on_ready_cuts_clockWithin

end Hilbert16.CleanRoom
