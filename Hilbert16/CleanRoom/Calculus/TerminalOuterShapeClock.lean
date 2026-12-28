import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.SideIndependentProxyComparison
import Hilbert16.CleanRoom.Calculus.TerminalCutoffClock
import Hilbert16.CleanRoom.Calculus.TerminalInnerComparisonClock
import Hilbert16.CleanRoom.Calculus.TerminalOuterBandClock
import Hilbert16.CleanRoom.Calculus.TerminalOuterPositivityClock
import Hilbert16.CleanRoom.Calculus.TerminalOuterZerosClock
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.BiasDomination
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.OuterBandBarrier
import Hilbert16.Separation.Pending.DominatedOuterBandControl
import Hilbert16.Separation.ProxyComparisons
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TerminalBarrier
/-! # Comparison of the outer proxy barrier

The same comparison factor works throughout the corrected cut.
The cut and side estimates preserve the numerical clock allowance.
Source: `03-separation.tex:91–112,372–433,1335–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The gap-dependent comparison has a numerical factor. The other
choice bounds the later scales just by the leading scale. -/
def outerComparisonFactor (m : ℕ) (weight : ℝ) (absorbWeight : Bool) : ℝ :=
  (if absorbWeight then 3 else 2 + |weight| * (m : ℝ)) * (Real.exp 1 + 1)

theorem exists_fullCoupled_comparison_threshold_explicit_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (error : VanishingModulus) (weightBound : ℝ)
    {v : ℝ} (clockBound : ClockValuesAtMost Q.far.threshold v) (absorbWeight : Bool := false) :
    ∃ (far : CoupledFarThreshold G) (D : ℝ), D = outerComparisonFactor m weightBound absorbWeight ∧ 0 < D ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (W K : ℝ) (z : ℂ) (scale : Fin m → ℂ) (L : ℂ),
        z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p →
        far.threshold.Ready (A.test i).path z.re →
        0 ≤ W → W ≤ weightBound → 0 ≤ K →
        (∀ r, p ≤ r →
          ‖scale r - fullCoupledRate G i r z‖ ≤ error.value z.re) →
        ‖L - fullRawLog G i p z‖ ≤ error.value z.re →
        1 ≤ L.re ∧
          (∀ r, p ≤ r → ‖scale r‖ ≤ D * (A.test i).path.scale p z.re) ∧
          ‖scale p - (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r -
        scale p / Complex.exp ((K : ℂ) * Complex.log L)‖ ≤ D * (A.test i).path.scale p z.re := by
  obtain ⟨base, baseClock, hbase, hgeometry⟩ :=
    exists_coupled_threshold_error_and_height_clockWithin Q.far clockBound zero_lt_one
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨clock, clockBound, hclockBase, hfloor⟩ := exists_coupled_threshold_real_floor_clockWithin base baseClock U
  let level := if absorbWeight then max 3 (Real.log (1 + |weightBound| * (m : ℝ))) else 3
  let far := enlargeCoupledFarThresholdClockFree clock level
  let D := outerComparisonFactor m weightBound absorbWeight
  have hfactor : 0 ≤ |weightBound| * (m : ℝ) := mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hD : 0 < D := by
    unfold D outerComparisonFactor
    split <;> positivity
  have levelGe : 3 ≤ level := by unfold level; split; exact le_max_left _ _; exact le_rfl
  refine ⟨far, D, rfl, hD, clockBound.enlargeClockFree level,
    fun i u h => hbase i u (hclockBase i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i W K z scale L hz hready hW hWupper hK hscale hlog
  obtain ⟨sign, hsign⟩ := hz
  have horiginal := (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hsign
  have hpath := path_start_lt_of_coupledDomain_mem (A.test i).geometry horiginal
  have hclockReady := raiseComparisonThreshold_ready_base hready
  have hbaseReady := hclockBase i z.re hclockReady
  have herr := (hgeometry i z.re hbaseReady
    ((A.test i).geometry.commonStart_lt_of_mem_coupledDomain horiginal)).1
  have hsmall := (hU z.re (hfloor i z.re hpath.le hclockReady).le).le
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
  have href := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
  rw [hexpr] at href
  change level ≤ (A.test i).path.referenceLog p z.re at href
  have original : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p := ⟨sign, hsign⟩
  have scaleSmall r hr := (hscale r hr).trans hsmall
  have logSmall := hlog.trans hsmall
  have level0 : 0 ≤ level := (by norm_num : (0 : ℝ) ≤ 3).trans levelGe
  by_cases useGap : absorbWeight = true
  · have gap (r : Fin m) (hr : p < r) : Real.log (1 + W * (m : ℝ)) ≤
        (A.test i).path.referenceLog p z.re - (A.test i).path.referenceLog r z.re := by
      obtain ⟨g, hg, expr⟩ := A.gap_comparisons p r hr
      have readyGap := enlargeClockFree_level hready hg (by rw [expr]; trivial)
      rw [expr] at readyGap
      simp only [RateExpression.eval] at readyGap
      have gapLevel : level ≤ (A.test i).path.referenceLog p z.re - (A.test i).path.referenceLog r z.re := by
        linarith only [readyGap]
      have ordered : 1 + W * (m : ℝ) ≤ 1 + |weightBound| * (m : ℝ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (hWupper.trans (le_abs_self _)) (Nat.cast_nonneg m))
      have logarithm := Real.log_le_log (by positivity : 0 < 1 + W * (m : ℝ)) ordered
      have hlevel : Real.log (1 + |weightBound| * (m : ℝ)) ≤ level := by
        simpa only [level, ite_eq_left useGap] using (le_max_right (3 : ℝ) (Real.log (1 + |weightBound| * (m : ℝ))))
      exact logarithm.trans (hlevel.trans gapLevel)
    obtain ⟨positive, scales, barrier⟩ := fullCoupled_proxy_comparisons_of_weight_gap Q scale L
      original herr (levelGe.trans href) hW hK gap scaleSmall logSmall
    refine ⟨positive, fun r hr => (scales r hr).trans ?_, ?_⟩
    · simp only [D, outerComparisonFactor, ite_eq_left useGap]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (1 : ℝ)]) (Real.exp_pos _).le
    · simpa only [D, outerComparisonFactor, ite_eq_left useGap] using barrier
  have ⟨hpositive, hscales, hbarrier⟩ := fullCoupled_proxy_comparisons Q scale L
    original (referenceLog_antitone_of_clockFree_enlargement clock level0 hready)
    herr (levelGe.trans href) hW hK scaleSmall logSmall
  have hrefNonneg : 0 ≤ (A.test i).path.scale p z.re := (Real.exp_pos _).le
  have hcoefficient : 2 + W * (m : ℝ) ≤ 2 + |weightBound| * (m : ℝ) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (hWupper.trans (le_abs_self _)) (Nat.cast_nonneg _))
  have hcommon : (Real.exp 1 + 1) ≤ D := by
    simp only [D, outerComparisonFactor, ite_eq_right useGap]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ 2 + |weightBound| * m by linarith only [hfactor])
      (show 0 ≤ Real.exp 1 + 1 by positivity)
  refine ⟨hpositive, fun r hr => (hscales r hr).trans
    (mul_le_mul_of_nonneg_right hcommon hrefNonneg), ?_⟩
  simpa only [D, outerComparisonFactor, ite_eq_right useGap] using
    hbarrier.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoefficient (by positivity)) hrefNonneg)

theorem exists_inward_coupled_corrections_with_inner_positivity_explicit_clockWithin    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) (absorbWeight : Bool := false) :
    ∃ (far : CoupledFarThreshold G) (error : VanishingModulus)
      (bias : ℂ → ℂ) (cutFloor D : ℝ), 0 ≤ cutFloor ∧ D = outerComparisonFactor m Q.sideWeight absorbWeight ∧ 0 < D ∧ ClockValuesAtMost far.threshold v ∧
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
        (∀ z ∈ U,
          (∀ r, p ≤ r → ‖inwardBiasedCoupledRate G i ub bias r z‖ ≤
            D * (A.test i).path.scale p z.re) ∧
          ‖inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z‖ ≤ D * (A.test i).path.scale p z.re) ∧
        (∀ sign z,
          z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p →
          ub < z.re → 0 ≤ signedHeight sign z →
          signedHeight sign z ≤ ((A.test i).geometry.room sign p).good z.re →
          0 < (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z).re) ∧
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
    exists_inward_coupled_corrections_with_outer_zeros_clockWithin G Q clock
  obtain ⟨comparison, D, hDeq, hD, comparisonClock, _, hcomparison⟩ :=
    exists_fullCoupled_comparison_threshold_explicit_clockWithin G Q error Q.sideWeight clock absorbWeight
  obtain ⟨far, farClock, hcombined, hpositive⟩ :=
    exists_fullCoupled_inner_barrier_positive_threshold_clockWithin
      (combineCoupledFarThreshold base comparison) Q error Q.sideWeight clock
      (clockValuesAtMost_combine baseClock comparisonClock)
  have hbase (i : ι) (u : ℝ) (h : far.threshold.Ready (A.test i).path u) :
      base.threshold.Ready (A.test i).path u :=
    (combineCoupledFarThreshold_ready (hcombined i u h)).1
  refine ⟨far, error, bias, cutFloor, D, hfloor, hDeq, hD, farClock,
    fun i u h => hQ i u (hbase i u h),
    hbiasAnalytic, hbiasLimit, hbiasSector, hbiasSmall, ?_⟩
  intro i ub hub hanchor hcutReady
  obtain ⟨_, hscale, hlog, hidentity, hscaleError, hlogError, hlogLower, hpoint⟩ :=
    hcorrection i ub hub hanchor (fun u hu => hbase i u (hcutReady u hu))
  refine ⟨fun z hz => hcutReady z.re hz.2.le, hscale, hlog, hidentity,
    hscaleError, hlogError, hlogLower, ?_, ?_, hpoint⟩
  · intro z hz
    have hready := hcutReady z.re hz.2.le
    have hcomparisonReady := (combineCoupledFarThreshold_ready (hcombined i z.re hready)).2
    exact (hcomparison i (A.test i).geometry.sideWeight (A.test i).geometry.sidePower z
      (fun r => inwardBiasedCoupledRate G i ub bias r z)
      (inwardBiasedCoupledLogarithm G i ub bias p z) hz.1 hcomparisonReady
      (A.test i).geometry.sideWeight_positive.le (Q.side_weight_bound i)
      (by linarith [(A.test i).geometry.sidePower_lower])
      (fun r hr => hscaleError r z hr hz) (hlogError p z (Or.inl le_rfl) hz)).2
  · intro sign z hz hcut hheight hgood
    have hU : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
        {z : ℂ | ub < z.re} := ⟨⟨sign, hz⟩, hcut⟩
    exact hpositive i sign z (fun r => inwardBiasedCoupledRate G i ub bias r z)
      (inwardBiasedCoupledLogarithm G i ub bias p z)
      (A.test i).geometry.sideWeight (A.test i).geometry.sidePower hz hheight hgood
      (hcutReady z.re hcut.le) (A.test i).geometry.sideWeight_positive.le
      (Q.side_weight_bound i) (A.test i).geometry.sidePower_lower
      (fun r hr => hscaleError r z hr hU) (hlogError p z (Or.inl le_rfl) hU)

theorem exists_inward_coupled_corrections_with_inner_positivity_dominated_explicit_clockWithin    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) (absorbWeight : Bool := false) :
    ∃ (far : CoupledFarThreshold G) (error : VanishingModulus)
      (bias : ℂ → ℂ) (cutFloor D : ℝ), 0 ≤ cutFloor ∧ D = outerComparisonFactor m Q.sideWeight absorbWeight ∧ 0 < D ∧ ClockValuesAtMost far.threshold v ∧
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
        (∀ z ∈ U,
          (∀ r, p ≤ r → ‖inwardBiasedCoupledRate G i ub bias r z‖ ≤
            D * (A.test i).path.scale p z.re) ∧
          ‖inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z‖ ≤ D * (A.test i).path.scale p z.re) ∧
        (∀ sign z,
          z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p →
          ub < z.re → 0 ≤ signedHeight sign z →
          signedHeight sign z ≤ ((A.test i).geometry.room sign p).good z.re →
          0 < (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z).re) ∧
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
    exists_inward_coupled_corrections_with_outer_zeros_dominated_clockWithin G Q clock
  obtain ⟨comparison, D, hDeq, hD, comparisonClock, _, hcomparison⟩ :=
    exists_fullCoupled_comparison_threshold_explicit_clockWithin G Q error Q.sideWeight clock absorbWeight
  obtain ⟨far, farClock, hcombined, hpositive⟩ :=
    exists_fullCoupled_inner_barrier_positive_threshold_clockWithin
      (combineCoupledFarThreshold base comparison) Q error Q.sideWeight clock
      (clockValuesAtMost_combine baseClock comparisonClock)
  have hbase (i : ι) (u : ℝ) (h : far.threshold.Ready (A.test i).path u) :
      base.threshold.Ready (A.test i).path u :=
    (combineCoupledFarThreshold_ready (hcombined i u h)).1
  refine ⟨far, error, bias, cutFloor, D, hfloor, hDeq, hD, farClock,
    fun i u h => hQ i u (hbase i u h),
    hbiasAnalytic, hbiasLimit, hbiasSector, hbiasSmall,
    hdom.mono (fun i u h => hbase i u h) le_rfl, ?_⟩
  intro i ub hub hanchor hcutReady
  obtain ⟨_, hscale, hlog, hidentity, hscaleError, hlogError, hlogLower, hpoint⟩ :=
    hcorrection i ub hub hanchor (fun u hu => hbase i u (hcutReady u hu))
  refine ⟨fun z hz => hcutReady z.re hz.2.le, hscale, hlog, hidentity,
    hscaleError, hlogError, hlogLower, ?_, ?_, hpoint⟩
  · intro z hz
    have hready := hcutReady z.re hz.2.le
    have hcomparisonReady := (combineCoupledFarThreshold_ready (hcombined i z.re hready)).2
    exact (hcomparison i (A.test i).geometry.sideWeight (A.test i).geometry.sidePower z
      (fun r => inwardBiasedCoupledRate G i ub bias r z)
      (inwardBiasedCoupledLogarithm G i ub bias p z) hz.1 hcomparisonReady
      (A.test i).geometry.sideWeight_positive.le (Q.side_weight_bound i)
      (by linarith [(A.test i).geometry.sidePower_lower])
      (fun r hr => hscaleError r z hr hz) (hlogError p z (Or.inl le_rfl) hz)).2
  · intro sign z hz hcut hheight hgood
    have hU : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
        {z : ℂ | ub < z.re} := ⟨⟨sign, hz⟩, hcut⟩
    exact hpositive i sign z (fun r => inwardBiasedCoupledRate G i ub bias r z)
      (inwardBiasedCoupledLogarithm G i ub bias p z)
      (A.test i).geometry.sideWeight (A.test i).geometry.sidePower hz hheight hgood
      (hcutReady z.re hcut.le) (A.test i).geometry.sideWeight_positive.le
      (Q.side_weight_bound i) (A.test i).geometry.sidePower_lower
      (fun r hr => hscaleError r z hr hU) (hlogError p z (Or.inl le_rfl) hU)

theorem exists_inward_coupled_corrections_with_outer_band_control_dominated_explicit_clockWithin    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) (absorbWeight : Bool := false) :
    ∃ (far : CoupledFarThreshold G) (error rawError : VanishingModulus)
      (bias : ℂ → ℂ) (cutFloor D : ℝ), 0 ≤ cutFloor ∧ D = outerComparisonFactor m Q.sideWeight absorbWeight ∧ 0 < D ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      (∀ i u, (A.test i).geometry.commonStart < u → far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.error.value u ≤ 1 ∧ 18 ≤ (A.test i).path.referenceLog p u) ∧
      AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re} ∧
      Tendsto bias (comap Complex.re atTop) (𝓝 0) ∧
      (∀ z : ℂ, cutFloor ≤ z.re → ‖bias z‖ ≤ 1) ∧
      (∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 → ‖bias z‖ ≤ 2 * (bias z).re) ∧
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
        (∀ z ∈ U,
          (∀ r, p ≤ r → ‖inwardBiasedCoupledRate G i ub bias r z‖ ≤
            D * (A.test i).path.scale p z.re) ∧
          ‖inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z‖ ≤ D * (A.test i).path.scale p z.re) ∧
        (∀ sign z,
          z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p →
          ub < z.re → 0 ≤ signedHeight sign z →
          signedHeight sign z ≤ ((A.test i).geometry.room sign p).good z.re →
          0 < (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z).re) ∧
        (∀ u, (A.test i).geometry.commonStart < u → ub < u →
          ∀ sign,
          let goodZ := atHeight sign u (((A.test i).geometry.room sign p).good u)
          (((A.test i).geometry.determination sign p).scale p goodZ).re / 2 ≤
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower goodZ).re ∧
          ∃ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
              (((A.test i).geometry.room sign p).side u),
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (atHeight sign u v)).re = 0) ∧
        ∀ sign z, z ∈ ((A.test i).geometry.room sign p).domain →
          z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p → ub < z.re →
          ‖inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower z -
            ((A.test i).geometry.determination sign p).barrier p
              (A.test i).geometry.sideWeight (A.test i).geometry.sidePower z‖ ≤
            rawError.value z.re := by
  obtain ⟨base, error, bias, cutFloor, D, hfloor, hDeq, hD, baseClock, hQ,
      hbiasAnalytic, hbiasLimit, hbiasSector, hbiasSmall, hdom, hcorrection⟩ :=
    exists_inward_coupled_corrections_with_inner_positivity_dominated_explicit_clockWithin G Q clock absorbWeight
  obtain ⟨raw, K, hK, rawClock, _, hraw⟩ := exists_fullCoupled_outer_band_comparison_threshold_clockWithin G Q clock
  let delta : VanishingModulus :=
    { value := fun u => error.value u + K * Real.exp (-u)
      nonnegative := fun u => add_nonneg (error.nonnegative u)
        (mul_nonneg hK.le (Real.exp_pos _).le)
      tends_zero := by simpa only [mul_zero, add_zero] using
        error.tends_zero.add (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K) }
  let coefficient : ℝ := 2 + |Q.sideWeight| * m
  have hcoefficient : 0 ≤ coefficient := by dsimp only [coefficient]; positivity
  let rawError : VanishingModulus :=
    { value := fun u => coefficient * delta.value u
      nonnegative := fun u => mul_nonneg hcoefficient (delta.nonnegative u)
      tends_zero := by simpa only [mul_zero] using delta.tends_zero.const_mul coefficient }
  obtain ⟨T, hsmall⟩ := eventually_atTop.mp
    (delta.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨geometryFar, geometryClock, hgeometryBase, hgeometry⟩ :=
    exists_coupled_threshold_error_and_height_clockWithin (combineCoupledFarThreshold base raw)
      (clockValuesAtMost_combine baseClock rawClock) zero_lt_one
  obtain ⟨far, farClock, hclock, hrealFloor⟩ :=
    exists_coupled_threshold_real_floor_clockWithin (enlargeCoupledFarThresholdClockFree geometryFar 18)
      (geometryClock.enlargeClockFree 18) T
  have hreadyBase (i : ι) (u : ℝ) (h : far.threshold.Ready (A.test i).path u) :
      base.threshold.Ready (A.test i).path u ∧ raw.threshold.Ready (A.test i).path u :=
    combineCoupledFarThreshold_ready
      (hgeometryBase i u (raiseComparisonThreshold_ready_base (hclock i u h)))
  have hnumeric (i : ι) (u : ℝ) (hpath : (A.test i).geometry.commonStart < u)
      (hready : far.threshold.Ready (A.test i).path u) :
      (A.test i).geometry.error.value u ≤ 1 ∧ 18 ≤ (A.test i).path.referenceLog p u := by
    have hgeom := (hgeometry i u
      (raiseComparisonThreshold_ready_base (hclock i u hready)) hpath).1
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have href := enlargeClockFree_level (hclock i u hready) he (by rw [hexpr]; trivial)
    rw [hexpr] at href
    exact ⟨hgeom, href⟩
  have hdomFar : BiasDominates Q far cutFloor bias :=
    BiasDominates.mono hdom (fun i u h => (hreadyBase i u h).1) le_rfl
  refine ⟨far, error, rawError, bias, cutFloor, D, hfloor, hDeq, hD, farClock,
    fun i u h => hQ i u (hreadyBase i u h).1, hnumeric,
    hbiasAnalytic, hbiasLimit, hbiasSmall, hbiasSector, hdomFar, ?_⟩
  intro i ub hub hanchor hcutReady
  obtain ⟨_, hscaleAnalytic, hlogAnalytic, hidentity, hscaleError, hlogError,
      hlogLower, hbounds, hinner, hpoint⟩ :=
    hcorrection i ub hub hanchor (fun u hu => (hreadyBase i u (hcutReady u hu)).1)
  refine ⟨fun z hz => hcutReady z.re hz.2.le, hscaleAnalytic, hlogAnalytic,
    hidentity, hscaleError, hlogError, hlogLower, hbounds, hinner, ?_, ?_⟩
  · intro u hcommon hcut sign
    obtain ⟨_, hgoodLower, _, _, _, v, hv, hzero, _, _⟩ := (hpoint u hcommon hcut).2 sign
    exact ⟨hgoodLower, v, hv, hzero⟩
  · intro sign z hband hd hcut
    have hready := hcutReady z.re hcut.le
    have hpath := path_start_lt_of_band_mem (A.test i).geometry hband
    have hsmallDelta : delta.value z.re ≤ 1 :=
      (hsmall z.re (hrealFloor i z.re hpath.le hready).le).le
    have hgeom := (hnumeric i z.re ((A.test i).geometry.commonStart_lt_of_mem_room hband) hready).1
    have href := (hnumeric i z.re ((A.test i).geometry.commonStart_lt_of_mem_room hband) hready).2
    have hL : 17 ≤ (((A.test i).geometry.determination sign p).logarithm p z).re := by
      have h := (abs_le.mp ((A.test i).geometry.angular_real sign p p z le_rfl hband)).1
      linarith
    have hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
        {w : ℂ | ub < w.re} := ⟨⟨sign, hd⟩, hcut⟩
    have hrawBounds (r : Fin m) (hr : p ≤ r) :=
      hraw i sign r z hr hband hd (hreadyBase i z.re hready).2
    have hscale (r : Fin m) (hr : p ≤ r) :
        ‖inwardBiasedCoupledRate G i ub bias r z -
          ((A.test i).geometry.determination sign p).scale r z‖ ≤ delta.value z.re :=
      (norm_sub_le_norm_sub_add_norm_sub _ (fullCoupledRate G i r z) _).trans
        (add_le_add (hscaleError r z hr hz) (hrawBounds r hr).2)
    have hlog : ‖inwardBiasedCoupledLogarithm G i ub bias p z -
        ((A.test i).geometry.determination sign p).logarithm p z‖ ≤ 1 := by
      apply le_trans _ hsmallDelta
      exact (norm_sub_le_norm_sub_add_norm_sub _ (fullRawLog G i p z) _).trans
        (add_le_add (hlogError p z (Or.inl le_rfl) hz) (hrawBounds p le_rfl).1)
    have hbound := norm_band_barrier_sub_le_of_compatible_lifts
      ((A.test i).geometry.determination sign p) p
      (fun r => inwardBiasedCoupledRate G i ub bias r z)
      (inwardBiasedCoupledLogarithm G i ub bias p z)
      (A.test i).geometry.sideWeight_positive.le (A.test i).geometry.sidePower_lower
      (A.test i).geometry.sidePower_upper (delta.nonnegative z.re) hsmallDelta hL
      (hidentity p z le_rfl hz) hlog hscale
    have hform : inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
        (A.test i).geometry.sidePower z =
        scalePowerBarrier (inwardBiasedCoupledRate G i ub bias p z)
          (inwardBiasedCoupledLogarithm G i ub bias p z) (A.test i).geometry.sidePower -
            ((A.test i).geometry.sideWeight : ℂ) *
              ∑ r ∈ Finset.univ.filter (p < ·), inwardBiasedCoupledRate G i ub bias r z := by
      unfold inwardBiasedCoupledBarrier scalePowerBarrier
      ring
    rw [hform]
    apply hbound.trans
    change (2 + (A.test i).geometry.sideWeight * m) * delta.value z.re ≤
      (2 + |Q.sideWeight| * m) * delta.value z.re
    have hW := (Q.side_weight_bound i).trans (le_abs_self Q.sideWeight)
    exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg m)))
      (delta.nonnegative z.re)

#print axioms exists_fullCoupled_comparison_threshold_explicit_clockWithin
#print axioms exists_inward_coupled_corrections_with_inner_positivity_explicit_clockWithin
#print axioms exists_inward_coupled_corrections_with_inner_positivity_dominated_explicit_clockWithin
#print axioms exists_inward_coupled_corrections_with_outer_band_control_dominated_explicit_clockWithin

end Hilbert16.CleanRoom
