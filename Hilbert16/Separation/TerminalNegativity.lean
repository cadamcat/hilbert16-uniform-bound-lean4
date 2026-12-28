import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CompatibleRates
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.ProxyComparisons
import Hilbert16.Separation.ProxyCorrections
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TerminalBarrier
/-!
A common holomorphic inward bias dominates the actual terminal trace
errors. The corrected barrier is negative at both original outer sides,
with a continuous terminal representative and a negative interior germ.
The analytic corrections and their common approximation modulus are retained
on every prescribed ready cut. Source: §3, lines 413–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A small continuous inward bias preserves continuity of the full
terminal barrier at a point with a sufficiently positive logarithm. -/
theorem continuousAt_terminalInwardBarrier (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {ub W K : ℝ} {bias : ℂ → ℂ} {z : ℂ}
    (hscale : ∀ r, p ≤ r → ContinuousAt (terminalCoupledRate G i sign ub r) z)
    (hlog : ContinuousAt (terminalCoupledLogarithm G i sign ub p) z)
    (hbias : ContinuousAt bias z)
    (hL : 17 ≤ (terminalCoupledLogarithm G i sign ub p z).re)
    (hsmall : ‖bias z‖ ≤ 1) :
    ContinuousAt (terminalInwardBarrier G i sign ub W K bias) z := by
  let L := terminalCoupledLogarithm G i sign ub p
  have hrelative : ‖bias z‖ / Real.exp (L z).re ≤ (1 : ℝ) / 2 := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (L z).re]
  have hnewLog : ContinuousAt (fun w => subtractiveLogLift (L w) (bias w)) z :=
    continuousAt_subtractiveLogLift hlog hbias hrelative
  have hliftOne : ‖subtractiveLogLift (L z) (bias z) - L z‖ ≤ 1 := by
    apply (subtractiveLogLift_properties hrelative).2.trans
    rw [div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (L z).re]
  have hnewPositive : 0 < (subtractiveLogLift (L z) (bias z)).re := by
    have hreal := (abs_le.mp ((Complex.abs_re_le_norm _).trans hliftOne)).1
    simp only [Complex.sub_re] at hreal
    linarith
  have hslit := Complex.mem_slitPlane_iff.mpr (Or.inl hnewPositive)
  have hden : ContinuousAt (fun w => Complex.exp
      ((K : ℂ) * Complex.log (subtractiveLogLift (L w) (bias w)))) z :=
    (continuousAt_const.mul (hnewLog.clog hslit)).cexp
  have hnewScale := (hscale p le_rfl).sub hbias
  exact (hnewScale.sub (hnewScale.div hden (Complex.exp_ne_zero _))).sub
    (continuousAt_const.mul (tendsto_finsetSum _ fun r hr =>
      hscale r (Finset.mem_filter.mp hr).2.le))

/-- The full terminal barrier keeps the quantitative real decrease of
the current scale, because all later terms remain unchanged. -/
theorem terminalInwardBarrier_decrease (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {ub W K : ℝ} {bias : ℂ → ℂ} {z : ℂ}
    (hidentity : Complex.exp (terminalCoupledLogarithm G i sign ub p z) =
      terminalCoupledRate G i sign ub p z)
    (hL : 17 ≤ (terminalCoupledLogarithm G i sign ub p z).re)
    (hK : 2 ≤ K) (hKupper : K ≤ 4) (hsmall : ‖bias z‖ ≤ 1)
    (hsector : ‖bias z‖ ≤ 2 * (bias z).re) :
    (terminalInwardBarrier G i sign ub W K bias z).re ≤
      (terminalCoupledBarrier G i sign ub W K z).re - (3 / 4 : ℝ) * (bias z).re := by
  have h := (scalePowerBarrier_subtractive_decrease hL hK hKupper hsmall hsector).2.2.2
  rw [hidentity] at h
  dsimp only [terminalInwardBarrier, terminalCoupledBarrier]
  simp only [Complex.sub_re]
  linarith

/-- The full inward-biased barrier agrees with its continuous terminal
representative when approaching the old side from the clipped domain. -/
theorem terminalInwardBarrier_germ_at_side (Q : CoupledQuantitativeControl G)
    (i : ι) (sign : Bool) (ub W K : ℝ) (bias : ℂ → ℂ) {u : ℝ}
    (hu : (A.test i).geometry.commonStart < u) :
    terminalInwardBarrier G i sign ub W K bias =ᶠ[
      𝓝[coupledDomain (rootClippedGeometry (A.test i).geometry) sign p]
        (atHeight sign u (((A.test i).geometry.room sign p).side u))]
      inwardBiasedCoupledBarrier G i ub bias W K := by
  filter_upwards [terminalCoupled_germs_at_side Q i sign ub hu] with z hz
  have hsum : ∑ r ∈ Finset.univ.filter (p < ·), terminalCoupledRate G i sign ub r z =
      ∑ r ∈ Finset.univ.filter (p < ·), correctedFullCoupledRate G i ub r z := by
    exact Finset.sum_congr rfl fun r hr => (hz r (Finset.mem_filter.mp hr).2.le).1
  have hsumBiased : ∑ r ∈ Finset.univ.filter (p < ·), inwardBiasedCoupledRate G i ub bias r z =
      ∑ r ∈ Finset.univ.filter (p < ·), correctedFullCoupledRate G i ub r z := by
    apply Finset.sum_congr rfl
    intro r hr
    simp only [inwardBiasedCoupledRate, ite_eq_right (ne_of_gt (Finset.mem_filter.mp hr).2)]
  unfold terminalInwardBarrier inwardBiasedCoupledBarrier
  rw [hsum, hsumBiased, (hz p le_rfl).1, (hz p le_rfl).2]
  simp only [inwardBiasedCoupledRate, inwardBiasedCoupledLogarithm, ite_true, scalePowerBarrier]
  ring

/-- A single common bias gives negative terminal traces for the actual
analytic correction families on every sufficiently late prescribed ready
cut. Both old sides have a definite negative margin, and the actual
interior barrier is negative near each of those sides. -/
theorem exists_inward_coupled_corrections_with_negative_terminal_traces
    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (error : VanishingModulus)
      (bias : ℂ → ℂ) (cutFloor : ℝ), 0 ≤ cutFloor ∧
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
  obtain ⟨terminalFar, terminalError, _, hterminal⟩ := exists_terminal_coupled_barrier_control G Q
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
  obtain ⟨biasFar, error, bias, cutFloor, hfloor, hQ, hbiasAnalytic, hbiasLimit,
      hbiasSector, hglobal, hcorrection⟩ :=
    exists_inward_coupled_proxy_corrections_with_global_bias_bounds G Q target
  obtain ⟨far, hbase, hgeometry⟩ := exists_coupled_threshold_error_and_height
    (combineCoupledFarThreshold biasFar terminalFar) zero_lt_one
  have hbiasReady {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      biasFar.threshold.Ready (A.test i).path u :=
    (combineCoupledFarThreshold_ready (hbase i u h)).1
  have hterminalReady {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      terminalFar.threshold.Ready (A.test i).path u :=
    (combineCoupledFarThreshold_ready (hbase i u h)).2
  refine ⟨far, error, bias, cutFloor, hfloor, fun i u h => hQ i u (hbiasReady h),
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

end Hilbert16.Separation

#print axioms Hilbert16.Separation.continuousAt_terminalInwardBarrier
#print axioms Hilbert16.Separation.terminalInwardBarrier_decrease
#print axioms Hilbert16.Separation.terminalInwardBarrier_germ_at_side
#print axioms Hilbert16.Separation.exists_inward_coupled_corrections_with_negative_terminal_traces
