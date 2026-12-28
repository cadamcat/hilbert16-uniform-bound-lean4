import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.TerminalCutoffClock
import Hilbert16.CleanRoom.Calculus.TerminalOuterBiasClock
import Hilbert16.CleanRoom.Calculus.TerminalOuterPositivityClock
import Hilbert16.Separation.AngularClosure
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.BiasDomination
import Hilbert16.Separation.CompatibleRates
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.OuterZeros
import Hilbert16.Separation.Pending.DominatedOuterZeros
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RealBarrier
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TerminalBarrier
import Hilbert16.Separation.VerticalZeros
/-! # Zeros of the outer barrier

The positive good contour and negative side trace locate the outer
zero. The inherited numerical gate keeps its clock allowance.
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

open private norm_eq_re_of_real from Hilbert16.Separation.RealBarrier

theorem exists_coupled_real_barrier_positive_threshold_clockWithin (base : CoupledFarThreshold G)
    (Q : CoupledQuantitativeControl G) (error : VanishingModulus) (weightBound : ℝ)
    {v : ℝ} (baseClock : ClockValuesAtMost base.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i u, (A.test i).geometry.commonStart < u → far.threshold.Ready (A.test i).path u →
        ∀ (scale : Fin m → ℂ) (L : ℂ) (W K : ℝ), 0 ≤ W → W ≤ weightBound → 1 ≤ K →
          (∀ r, p ≤ r → ‖scale r - fullCoupledRate G i r (u : ℂ)‖ ≤ error.value u) →
          ‖L - fullRawLog G i p (u : ℂ)‖ ≤ error.value u →
          Real.exp ((A.test i).path.referenceLog p u - 1) / 2 ≤
            (scale p - (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r -
              scale p / Complex.exp ((K : ℂ) * Complex.log L)).re := by
  obtain ⟨geometryFar, geometryClock, hbase, hgeometry⟩ :=
    exists_coupled_threshold_error_and_height_clockWithin base baseClock zero_lt_one
  obtain ⟨Uerror, herror⟩ := eventually_atTop.mp
    (error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨clock, clockBound, hclockBase, hfloor⟩ :=
    exists_coupled_threshold_real_floor_clockWithin geometryFar geometryClock Uerror
  let B := 1 + |weightBound| * (m : ℝ)
  have hB : 0 < B := by dsimp only [B]; positivity
  let T := max 18 (max (1 + Real.log (8 * B)) (2 + Real.log (16 * B)))
  have hT18 : 18 ≤ T := le_max_left _ _
  have hTsize : 1 + Real.log (8 * B) ≤ T :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hTgap : 2 + Real.log (16 * B) ≤ T :=
    (le_max_right _ _).trans (le_max_right _ _)
  let far := enlargeCoupledFarThresholdClockFree clock T
  refine ⟨far, clockBound.enlargeClockFree T, fun i u h => hbase i u (hclockBase i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i u hu hready scale L W K hW hWupper hK hscale hlog
  let raw (r : Fin m) := fullCoupledRate G i r (u : ℂ)
  let P := (raw p).re
  have hpath : (A.test i).path.start < u := (A.test i).geometry.path_start.trans_lt hu
  have hclockReady := raiseComparisonThreshold_ready_base hready
  have hgeom : (A.test i).geometry.error.value u ≤ 1 :=
    (hgeometry i u (hclockBase i u hclockReady) hu).1
  have herrorSmall : error.value u ≤ 1 := (herror u (hfloor i u hpath.le hclockReady).le).le
  have hWB : 1 + W * (m : ℝ) ≤ B := add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (hWupper.trans (le_abs_self _)) (Nat.cast_nonneg _))
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
  have href := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
  rw [hexpr] at href
  change T ≤ (A.test i).path.referenceLog p u at href
  have hrawBounds (r : Fin m) (hr : p ≤ r) := fullCoupledRate_real_bounds Q hu r hr
  have hPcompare : Real.exp ((A.test i).path.referenceLog p u - 1) ≤ P := by
    calc
      _ ≤ Real.exp ((A.test i).path.referenceLog p u - (A.test i).geometry.error.value u) :=
        Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := (hrawBounds p le_rfl).2.1
  have hPnonneg : 0 ≤ P := (Real.exp_pos _).le.trans hPcompare
  have hcurrent : 8 * B ≤ P := by
    calc
      _ = Real.exp (Real.log (8 * B)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((A.test i).path.referenceLog p u - 1) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := hPcompare
  have hlater : ∀ r, p < r → ‖raw r‖ ≤ P / (16 * B) := by
    intro r hr
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons p r hr
    have hgap := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at hgap
    dsimp only [RateExpression.eval] at hgap
    have hgapT : T ≤ (A.test i).path.referenceLog p u - (A.test i).path.referenceLog r u := by linarith
    have hreciprocal : Real.exp (2 - ((A.test i).path.referenceLog p u -
        (A.test i).path.referenceLog r u)) ≤ 1 / (16 * B) := by
      calc
        _ ≤ Real.exp (-Real.log (16 * B)) := Real.exp_le_exp.mpr (by linarith)
        _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
    have hrBounds := hrawBounds r hr.le
    have hrNonneg : 0 ≤ (raw r).re := (Real.exp_pos _).le.trans hrBounds.2.1
    calc
      _ = (raw r).re := norm_eq_re_of_real hrBounds.1 hrNonneg
      _ ≤ Real.exp ((A.test i).path.referenceLog r u + (A.test i).geometry.error.value u) := hrBounds.2.2
      _ ≤ Real.exp ((A.test i).path.referenceLog r u + 1) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp ((A.test i).path.referenceLog p u - 1) *
          Real.exp (2 - ((A.test i).path.referenceLog p u - (A.test i).path.referenceLog r u)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp ((A.test i).path.referenceLog p u - 1) * (1 / (16 * B)) :=
        mul_le_mul_of_nonneg_left hreciprocal (Real.exp_pos _).le
      _ ≤ P * (1 / (16 * B)) := mul_le_mul_of_nonneg_right hPcompare (by positivity)
      _ = P / (16 * B) := by ring
  have hlogLower : 16 ≤ L.re := by
    have hclip : (u : ℂ) ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p :=
      ⟨true, real_mem_rootClipped_coupledDomain (A.test i).geometry true p hu⟩
    have hraw := fullRawLog_re_lower G le_rfl hclip
    have hdiff := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hlog.trans herrorSmall))).1
    simp only [Complex.sub_re, Complex.ofReal_re] at hraw hdiff
    linarith
  have hpositive := barrier_re_ge_half_of_small_later_scales p raw scale L hW hWB hK hlogLower
    (hrawBounds p le_rfl).1 hcurrent hlater (fun r hr => (hscale r hr).trans herrorSmall)
  exact (div_le_div_of_nonneg_right hPcompare (by norm_num)).trans hpositive

theorem exists_inward_coupled_corrections_with_vertical_zeros_clockWithin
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
        ∀ u, (A.test i).geometry.commonStart < u → ub < u →
          Real.exp ((A.test i).path.referenceLog p u - 1) / 2 ≤
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (u : ℂ)).re ∧
          ∀ sign,
          let z := atHeight sign u (((A.test i).geometry.room sign p).side u)
          ContinuousAt (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias) z ∧
          (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias z).re ≤ -Real.exp (-u) ∧
          (∀ᶠ w in 𝓝[coupledDomain (rootClippedGeometry (A.test i).geometry) sign p] z,
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower w).re < 0) ∧
          ∃ v ∈ Ioo 0 (((A.test i).geometry.room sign p).side u),
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (atHeight sign u v)).re = 0 := by
  obtain ⟨base, error, bias, cutFloor, hfloor, baseClock, hQ, hbiasAnalytic, hbiasLimit,
      hbiasSector, hbiasSmall, hcorrection⟩ :=
    exists_inward_coupled_corrections_with_negative_terminal_traces_clockWithin G Q clock
  obtain ⟨far, farClock, hbase, hpositive⟩ :=
    exists_coupled_real_barrier_positive_threshold_clockWithin base Q error Q.sideWeight baseClock
  refine ⟨far, error, bias, cutFloor, hfloor, farClock, fun i u h => hQ i u (hbase i u h),
    hbiasAnalytic, hbiasLimit, hbiasSector, hbiasSmall, ?_⟩
  intro i ub hub hanchor hcutReady
  obtain ⟨_, hscale, hlog, hidentity, hscaleError, hlogError, hlogLower, hterminal⟩ :=
    hcorrection i ub hub hanchor (fun u hu => hbase i u (hcutReady u hu))
  refine ⟨fun z hz => hcutReady z.re hz.2.le, hscale, hlog, hidentity,
    hscaleError, hlogError, hlogLower, ?_⟩
  intro u hu hcut
  have hreal : (u : ℂ) ∈ fullCoupledDomain
      (rootClippedGeometry (A.test i).geometry) p ∩ {z : ℂ | ub < z.re} :=
    ⟨⟨true, real_mem_rootClipped_coupledDomain (A.test i).geometry true p hu⟩, hcut⟩
  have hbound := hpositive i u hu (hcutReady u hcut.le)
    (fun r => inwardBiasedCoupledRate G i ub bias r (u : ℂ))
    (inwardBiasedCoupledLogarithm G i ub bias p (u : ℂ))
    (A.test i).geometry.sideWeight (A.test i).geometry.sidePower
    (A.test i).geometry.sideWeight_positive.le (Q.side_weight_bound i)
    (by linarith [(A.test i).geometry.sidePower_lower])
    (fun r hr => by simpa only [Complex.ofReal_re] using hscaleError r (u : ℂ) hr hreal)
    (by simpa only [Complex.ofReal_re] using hlogError p (u : ℂ) (Or.inl le_rfl) hreal)
  change Real.exp ((A.test i).path.referenceLog p u - 1) / 2 ≤
    (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
      (A.test i).geometry.sidePower (u : ℂ)).re at hbound
  refine ⟨hbound, ?_⟩
  intro sign
  obtain ⟨hcontinuous, hnegative, hgerm⟩ := hterminal sign u hu hcut
  refine ⟨hcontinuous, hnegative, hgerm, ?_⟩
  exact exists_coupled_vertical_zero G hu hcut
    (continuousOn_inwardBiasedCoupledBarrier G hscale (hlog p (Or.inl le_rfl))
      (fun z hz => lt_of_lt_of_le (by norm_num) (hlogLower z hz)))
    ((by positivity : 0 < Real.exp ((A.test i).path.referenceLog p u - 1) / 2).trans_le hbound)
    hgerm

theorem exists_inward_coupled_corrections_with_vertical_zeros_dominated_clockWithin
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
        ∀ u, (A.test i).geometry.commonStart < u → ub < u →
          Real.exp ((A.test i).path.referenceLog p u - 1) / 2 ≤
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (u : ℂ)).re ∧
          ∀ sign,
          let z := atHeight sign u (((A.test i).geometry.room sign p).side u)
          ContinuousAt (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias) z ∧
          (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias z).re ≤ -Real.exp (-u) ∧
          (∀ᶠ w in 𝓝[coupledDomain (rootClippedGeometry (A.test i).geometry) sign p] z,
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower w).re < 0) ∧
          ∃ v ∈ Ioo 0 (((A.test i).geometry.room sign p).side u),
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (atHeight sign u v)).re = 0 := by
  obtain ⟨base, error, bias, cutFloor, hfloor, baseClock, hQ, hbiasAnalytic, hbiasLimit,
      hbiasSector, hbiasSmall, hdom, hcorrection⟩ :=
    exists_inward_coupled_corrections_with_negative_terminal_traces_dominated_clockWithin G Q clock
  obtain ⟨far, farClock, hbase, hpositive⟩ :=
    exists_coupled_real_barrier_positive_threshold_clockWithin base Q error Q.sideWeight baseClock
  refine ⟨far, error, bias, cutFloor, hfloor, farClock, fun i u h => hQ i u (hbase i u h),
    hbiasAnalytic, hbiasLimit, hbiasSector, hbiasSmall, hdom.mono hbase le_rfl, ?_⟩
  intro i ub hub hanchor hcutReady
  obtain ⟨_, hscale, hlog, hidentity, hscaleError, hlogError, hlogLower, hterminal⟩ :=
    hcorrection i ub hub hanchor (fun u hu => hbase i u (hcutReady u hu))
  refine ⟨fun z hz => hcutReady z.re hz.2.le, hscale, hlog, hidentity,
    hscaleError, hlogError, hlogLower, ?_⟩
  intro u hu hcut
  have hreal : (u : ℂ) ∈ fullCoupledDomain
      (rootClippedGeometry (A.test i).geometry) p ∩ {z : ℂ | ub < z.re} :=
    ⟨⟨true, real_mem_rootClipped_coupledDomain (A.test i).geometry true p hu⟩, hcut⟩
  have hbound := hpositive i u hu (hcutReady u hcut.le)
    (fun r => inwardBiasedCoupledRate G i ub bias r (u : ℂ))
    (inwardBiasedCoupledLogarithm G i ub bias p (u : ℂ))
    (A.test i).geometry.sideWeight (A.test i).geometry.sidePower
    (A.test i).geometry.sideWeight_positive.le (Q.side_weight_bound i)
    (by linarith [(A.test i).geometry.sidePower_lower])
    (fun r hr => by simpa only [Complex.ofReal_re] using hscaleError r (u : ℂ) hr hreal)
    (by simpa only [Complex.ofReal_re] using hlogError p (u : ℂ) (Or.inl le_rfl) hreal)
  change Real.exp ((A.test i).path.referenceLog p u - 1) / 2 ≤
    (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
      (A.test i).geometry.sidePower (u : ℂ)).re at hbound
  refine ⟨hbound, ?_⟩
  intro sign
  obtain ⟨hcontinuous, hnegative, hgerm⟩ := hterminal sign u hu hcut
  refine ⟨hcontinuous, hnegative, hgerm, ?_⟩
  exact exists_coupled_vertical_zero G hu hcut
    (continuousOn_inwardBiasedCoupledBarrier G hscale (hlog p (Or.inl le_rfl))
      (fun z hz => lt_of_lt_of_le (by norm_num) (hlogLower z hz)))
    ((by positivity : 0 < Real.exp ((A.test i).path.referenceLog p u - 1) / 2).trans_le hbound)
    hgerm

theorem exists_inward_coupled_corrections_with_outer_zeros_clockWithin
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
        ∀ u, (A.test i).geometry.commonStart < u → ub < u →
          Real.exp ((A.test i).path.referenceLog p u - 1) / 2 ≤
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (u : ℂ)).re ∧
          ∀ sign,
          let goodZ := atHeight sign u (((A.test i).geometry.room sign p).good u)
          0 < (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower goodZ).re ∧
          (((A.test i).geometry.determination sign p).scale p goodZ).re / 2 ≤
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower goodZ).re ∧
          let z := atHeight sign u (((A.test i).geometry.room sign p).side u)
          ContinuousAt (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias) z ∧
          (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias z).re ≤ -Real.exp (-u) ∧
          (∀ᶠ w in 𝓝[coupledDomain (rootClippedGeometry (A.test i).geometry) sign p] z,
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower w).re < 0) ∧
          ∃ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
              (((A.test i).geometry.room sign p).side u),
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (atHeight sign u v)).re = 0 ∧
            atHeight sign u v ∈ coupledInterior (A.test i).geometry sign p p ∧
            atHeight sign u v ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p := by
  obtain ⟨base, error, bias, cutFloor, hfloor, baseClock, hQ, hbiasAnalytic, hbiasLimit,
      hbiasSector, hbiasSmall, hcorrection⟩ :=
    exists_inward_coupled_corrections_with_vertical_zeros_clockWithin G Q clock
  obtain ⟨far, farClock, hbase, hpositive⟩ :=
    exists_belowGood_barrier_positive_threshold_clockWithin base Q error Q.sideWeight clock baseClock
  refine ⟨far, error, bias, cutFloor, hfloor, farClock, fun i u h => hQ i u (hbase i u h),
    hbiasAnalytic, hbiasLimit, hbiasSector, hbiasSmall, ?_⟩
  intro i ub hub hanchor hcutReady
  obtain ⟨_, hscale, hlog, hidentity, hscaleError, hlogError, hlogLower, hpoint⟩ :=
    hcorrection i ub hub hanchor (fun u hu => hbase i u (hcutReady u hu))
  refine ⟨fun z hz => hcutReady z.re hz.2.le, hscale, hlog, hidentity,
    hscaleError, hlogError, hlogLower, ?_⟩
  intro u hu hcut
  obtain ⟨hreal, hterminal⟩ := hpoint u hu hcut
  refine ⟨hreal, ?_⟩
  intro sign
  let geometry := (A.test i).geometry
  let goodZ := atHeight sign u ((geometry.room sign p).good u)
  have hzre : goodZ.re = u := atHeight_re _ _ _
  have hroomStart : (geometry.room sign p).start < u := by rwa [geometry.common_start]
  have hord := (geometry.room sign p).ordered u hroomStart
  have hgood := ((geometry.room sign p).collar_small u hroomStart).1
  have hcollar := (geometry.room sign p).collar_positive u hroomStart
  have hwidth := (geometry.room sign p).side_positive u hroomStart
  have hgoodSide : (geometry.room sign p).good u < (geometry.room sign p).side u := by linarith
  have hgoodUpper : (geometry.room sign p).good u < (geometry.room sign p).upper u := by linarith
  have hband : goodZ ∈ (geometry.room sign p).domain := good_height_mem_band _ hroomStart
  have hpiece : goodZ ∈ coupledInterior geometry sign p p :=
    height_mem_outer_interior_of_ge_good geometry sign p hu le_rfl hgoodUpper
  have hclip : goodZ ∈ coupledDomain (rootClippedGeometry geometry) sign p := by
    apply mem_rootClipped_coupledDomain_of_nonneg_below_outer_side geometry sign p
    · rwa [hzre]
    · simpa only [goodZ, signedHeight_atHeight] using hgood.le
    · simpa only [goodZ, signedHeight_atHeight, atHeight_re] using hgoodSide
  have horiginal := (rootClippedNarrowing geometry p).coupled_subset sign hclip
  have hU : goodZ ∈ fullCoupledDomain (rootClippedGeometry geometry) p ∩ {z : ℂ | ub < z.re} :=
    ⟨⟨sign, hclip⟩, by change ub < goodZ.re; rwa [hzre]⟩
  have hscalePure : ∀ r, p ≤ r →
      ‖inwardBiasedCoupledRate G i ub bias r goodZ -
        (geometry.determination sign p).scale r goodZ‖ ≤ error.value goodZ.re := by
    intro r hr
    have hraw := (fullCoupledRate_eqOn Q i sign r hr horiginal).trans
      ((G.packet i sign).rate_piece p le_rfl r goodZ hr hpiece horiginal)
    have h := hscaleError r goodZ hr hU
    rwa [hraw] at h
  have hlogPure : ‖inwardBiasedCoupledLogarithm G i ub bias p goodZ -
      (geometry.determination sign p).logarithm p goodZ‖ ≤ error.value goodZ.re := by
    have h := hlogError p goodZ (Or.inl le_rfl) hU
    rwa [fullRawLog_on_piece G le_rfl hpiece hclip p] at h
  have hgoodPositive := hpositive i sign p goodZ
    (fun r => inwardBiasedCoupledRate G i ub bias r goodZ)
    (inwardBiasedCoupledLogarithm G i ub bias p goodZ)
    geometry.sideWeight geometry.sidePower le_rfl hband
    (by simpa only [goodZ, signedHeight_atHeight] using hgood.le)
    (by simp only [goodZ, geometry, signedHeight_atHeight, atHeight_re, le_refl])
    (by rw [hzre]; exact hcutReady u hcut.le)
    geometry.sideWeight_positive.le (Q.side_weight_bound i) geometry.sidePower_lower
    hscalePure hlogPure
  change 0 < (inwardBiasedCoupledBarrier G i ub bias geometry.sideWeight
      geometry.sidePower goodZ).re ∧
    ((geometry.determination sign p).scale p goodZ).re / 2 ≤
      (inwardBiasedCoupledBarrier G i ub bias geometry.sideWeight geometry.sidePower goodZ).re
    at hgoodPositive
  obtain ⟨hcontinuous, hnegative, hgerm, _⟩ := hterminal sign
  refine ⟨hgoodPositive.1, hgoodPositive.2, hcontinuous, hnegative, hgerm, ?_⟩
  exact exists_coupled_outer_vertical_zero G hu hcut
    (continuousOn_inwardBiasedCoupledBarrier G hscale (hlog p (Or.inl le_rfl))
      (fun z hz => lt_of_lt_of_le (by norm_num) (hlogLower z hz)))
    hgoodPositive.1 hgerm

theorem exists_inward_coupled_corrections_with_outer_zeros_dominated_clockWithin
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
        ∀ u, (A.test i).geometry.commonStart < u → ub < u →
          Real.exp ((A.test i).path.referenceLog p u - 1) / 2 ≤
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (u : ℂ)).re ∧
          ∀ sign,
          let goodZ := atHeight sign u (((A.test i).geometry.room sign p).good u)
          0 < (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower goodZ).re ∧
          (((A.test i).geometry.determination sign p).scale p goodZ).re / 2 ≤
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower goodZ).re ∧
          let z := atHeight sign u (((A.test i).geometry.room sign p).side u)
          ContinuousAt (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias) z ∧
          (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias z).re ≤ -Real.exp (-u) ∧
          (∀ᶠ w in 𝓝[coupledDomain (rootClippedGeometry (A.test i).geometry) sign p] z,
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower w).re < 0) ∧
          ∃ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
              (((A.test i).geometry.room sign p).side u),
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (atHeight sign u v)).re = 0 ∧
            atHeight sign u v ∈ coupledInterior (A.test i).geometry sign p p ∧
            atHeight sign u v ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p := by
  obtain ⟨base, error, bias, cutFloor, hfloor, baseClock, hQ, hbiasAnalytic, hbiasLimit,
      hbiasSector, hbiasSmall, hdom, hcorrection⟩ :=
    exists_inward_coupled_corrections_with_vertical_zeros_dominated_clockWithin G Q clock
  obtain ⟨far, farClock, hbase, hpositive⟩ :=
    exists_belowGood_barrier_positive_threshold_clockWithin base Q error Q.sideWeight clock baseClock
  refine ⟨far, error, bias, cutFloor, hfloor, farClock, fun i u h => hQ i u (hbase i u h),
    hbiasAnalytic, hbiasLimit, hbiasSector, hbiasSmall,
    hdom.mono (fun i u h => hbase i u h) le_rfl, ?_⟩
  intro i ub hub hanchor hcutReady
  obtain ⟨_, hscale, hlog, hidentity, hscaleError, hlogError, hlogLower, hpoint⟩ :=
    hcorrection i ub hub hanchor (fun u hu => hbase i u (hcutReady u hu))
  refine ⟨fun z hz => hcutReady z.re hz.2.le, hscale, hlog, hidentity,
    hscaleError, hlogError, hlogLower, ?_⟩
  intro u hu hcut
  obtain ⟨hreal, hterminal⟩ := hpoint u hu hcut
  refine ⟨hreal, ?_⟩
  intro sign
  let geometry := (A.test i).geometry
  let goodZ := atHeight sign u ((geometry.room sign p).good u)
  have hzre : goodZ.re = u := atHeight_re _ _ _
  have hroomStart : (geometry.room sign p).start < u := by rwa [geometry.common_start]
  have hord := (geometry.room sign p).ordered u hroomStart
  have hgood := ((geometry.room sign p).collar_small u hroomStart).1
  have hcollar := (geometry.room sign p).collar_positive u hroomStart
  have hwidth := (geometry.room sign p).side_positive u hroomStart
  have hgoodSide : (geometry.room sign p).good u < (geometry.room sign p).side u := by linarith
  have hgoodUpper : (geometry.room sign p).good u < (geometry.room sign p).upper u := by linarith
  have hband : goodZ ∈ (geometry.room sign p).domain := good_height_mem_band _ hroomStart
  have hpiece : goodZ ∈ coupledInterior geometry sign p p :=
    height_mem_outer_interior_of_ge_good geometry sign p hu le_rfl hgoodUpper
  have hclip : goodZ ∈ coupledDomain (rootClippedGeometry geometry) sign p := by
    apply mem_rootClipped_coupledDomain_of_nonneg_below_outer_side geometry sign p
    · rwa [hzre]
    · simpa only [goodZ, signedHeight_atHeight] using hgood.le
    · simpa only [goodZ, signedHeight_atHeight, atHeight_re] using hgoodSide
  have horiginal := (rootClippedNarrowing geometry p).coupled_subset sign hclip
  have hU : goodZ ∈ fullCoupledDomain (rootClippedGeometry geometry) p ∩ {z : ℂ | ub < z.re} :=
    ⟨⟨sign, hclip⟩, by change ub < goodZ.re; rwa [hzre]⟩
  have hscalePure : ∀ r, p ≤ r →
      ‖inwardBiasedCoupledRate G i ub bias r goodZ -
        (geometry.determination sign p).scale r goodZ‖ ≤ error.value goodZ.re := by
    intro r hr
    have hraw := (fullCoupledRate_eqOn Q i sign r hr horiginal).trans
      ((G.packet i sign).rate_piece p le_rfl r goodZ hr hpiece horiginal)
    have h := hscaleError r goodZ hr hU
    rwa [hraw] at h
  have hlogPure : ‖inwardBiasedCoupledLogarithm G i ub bias p goodZ -
      (geometry.determination sign p).logarithm p goodZ‖ ≤ error.value goodZ.re := by
    have h := hlogError p goodZ (Or.inl le_rfl) hU
    rwa [fullRawLog_on_piece G le_rfl hpiece hclip p] at h
  have hgoodPositive := hpositive i sign p goodZ
    (fun r => inwardBiasedCoupledRate G i ub bias r goodZ)
    (inwardBiasedCoupledLogarithm G i ub bias p goodZ)
    geometry.sideWeight geometry.sidePower le_rfl hband
    (by simpa only [goodZ, signedHeight_atHeight] using hgood.le)
    (by simp only [goodZ, geometry, signedHeight_atHeight, atHeight_re, le_refl])
    (by rw [hzre]; exact hcutReady u hcut.le)
    geometry.sideWeight_positive.le (Q.side_weight_bound i) geometry.sidePower_lower
    hscalePure hlogPure
  change 0 < (inwardBiasedCoupledBarrier G i ub bias geometry.sideWeight
      geometry.sidePower goodZ).re ∧
    ((geometry.determination sign p).scale p goodZ).re / 2 ≤
      (inwardBiasedCoupledBarrier G i ub bias geometry.sideWeight geometry.sidePower goodZ).re
    at hgoodPositive
  obtain ⟨hcontinuous, hnegative, hgerm, _⟩ := hterminal sign
  refine ⟨hgoodPositive.1, hgoodPositive.2, hcontinuous, hnegative, hgerm, ?_⟩
  exact exists_coupled_outer_vertical_zero G hu hcut
    (continuousOn_inwardBiasedCoupledBarrier G hscale (hlog p (Or.inl le_rfl))
      (fun z hz => lt_of_lt_of_le (by norm_num) (hlogLower z hz)))
    hgoodPositive.1 hgerm

#print axioms exists_inward_coupled_corrections_with_vertical_zeros_clockWithin
#print axioms exists_inward_coupled_corrections_with_vertical_zeros_dominated_clockWithin
#print axioms exists_inward_coupled_corrections_with_outer_zeros_clockWithin
#print axioms exists_inward_coupled_corrections_with_outer_zeros_dominated_clockWithin

end Hilbert16.CleanRoom
