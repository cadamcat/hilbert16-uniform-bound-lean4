import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TerminalCutoffClock
import Hilbert16.CleanRoom.Calculus.TerminalWeightedComparisons
import Hilbert16.Separation.CoupledSlices
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.DerivativeBudget
import Hilbert16.Separation.FreeScaleDisks
import Hilbert16.Separation.FreeScaleTaylor
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LeadingRates
import Hilbert16.Separation.ProxyScaleTaylor
import Hilbert16.Separation.RawScaleTaylor
import Hilbert16.Separation.ReciprocalDisks
import Hilbert16.Separation.RemainderOscillation
/-! # Taylor estimates for the preceding rectangle coordinates

Source: `03-separation.tex:91–112,957–1004,1335–1427`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The Taylor and rate estimate retains the anchor-clock allowance. -/
theorem exists_dependent_leading_rate_threshold_clockWithin (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (r child : Fin m) (u : ℝ),
        (A.test i).geometry.commonStart < u → far.threshold.Ready (A.test i).path u →
        r ∉ Set.range F.freeNode → 0 < F.coefficient r child →
        (∀ l, l < child → F.coefficient r l = 0) →
        F.coefficient r child / 4 *
          ((A.test i).path.scale child u * (A.test i).path.rate child u) ≤
            (A.test i).path.rate r u ∧
        (A.test i).path.rate r u ≤ 2 * F.coefficient r child *
          ((A.test i).path.scale child u * (A.test i).path.rate child u) := by
  classical
  obtain ⟨δ, hδ, hcoeff⟩ := exists_coefficient_tail_tolerance F.coefficient
  let K : ℝ := 1 + ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹|
  let level := max 1 (max (-Real.log δ) (4 * A.commonBound * K))
  let far := enlargeCoupledFarThresholdClockFree base level
  refine ⟨far, clock.enlargeClockFree _, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i r child u hu hready hr hpositive hbefore
  have hlog : 1 ≤ (A.test i).path.referenceLog child u := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons child
    have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    exact (le_max_left _ _).trans h
  have hspeed : 4 * A.commonBound * K ≤ (A.test i).path.rate child u := by
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons child
    have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans h
  have hgap (l : Fin m) (hl : child < l) : -Real.log δ ≤
      (A.test i).path.referenceLog child u - (A.test i).path.referenceLog l u := by
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons child l hl
    have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    have hlevel : -Real.log δ ≤ level := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hinv : (F.coefficient r child)⁻¹ ≤ K := by
    have hsingle := Finset.single_le_sum
      (fun l (_ : l ∈ (Finset.univ : Finset (Fin m))) => abs_nonneg ((F.coefficient r l)⁻¹))
      (Finset.mem_univ child)
    have hrow : (∑ l : Fin m, |(F.coefficient r l)⁻¹|) ≤
        ∑ t : Fin m, ∑ l : Fin m, |(F.coefficient t l)⁻¹| := Finset.single_le_sum
      (fun t (_ : t ∈ (Finset.univ : Finset (Fin m))) =>
        Finset.sum_nonneg (fun l _ => abs_nonneg ((F.coefficient t l)⁻¹))) (Finset.mem_univ r)
    rw [abs_of_pos (inv_pos.mpr hpositive)] at hsingle
    dsimp only [K]
    linarith
  have hcoeffK : 1 ≤ F.coefficient r child * K := by
    have h := mul_le_mul_of_nonneg_left hinv hpositive.le
    rwa [mul_inv_cancel₀ hpositive.ne'] at h
  have hpayRate : 4 * A.commonBound ≤ F.coefficient r child * (A.test i).path.rate child u := by
    have h₁ := mul_le_mul_of_nonneg_left hcoeffK
      (show (0 : ℝ) ≤ 4 * A.commonBound from
        mul_nonneg (by norm_num) A.commonBound_positive.le)
    have h₂ := mul_le_mul_of_nonneg_left hspeed hpositive.le
    nlinarith only [h₁, h₂]
  have hscale : 1 ≤ (A.test i).path.scale child u := by
    exact Real.one_le_exp (zero_le_one.trans hlog)
  let X := (A.test i).path.scale child u * (A.test i).path.rate child u
  have hrate := (A.test i).geometry.rates_positive true child u
    (by rwa [(A.test i).geometry.common_start])
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hpay : A.commonBound ≤ F.coefficient r child / 4 * X := by
    have h := mul_le_mul_of_nonneg_right hscale (mul_nonneg hpositive.le hrate.le)
    dsimp only [X]
    nlinarith only [h, hpayRate]
  have htail := mul_le_mul_of_nonneg_right (hcoeff r child hpositive) hX
  have herror := abs_path_rate_sub_leading_le hu hr hδ hbefore hgap
  change |(A.test i).path.rate r u - F.coefficient r child * X| ≤ _ at herror
  obtain ⟨hlower, hupper⟩ := abs_le.mp herror
  constructor <;> nlinarith only [hlower, hupper, htail, hpay,
    mul_nonneg hpositive.le hX]

/-- The Taylor and rate estimate retains the anchor-clock allowance. -/
theorem exists_dependent_derivative_budget_threshold_clockWithin (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (r : Fin m) (u : ℝ),
        (A.test i).geometry.commonStart < u → far.threshold.Ready (A.test i).path u →
        r ∉ Set.range F.freeNode →
        (∑ l, |F.coefficient r l| * (A.test i).path.scale l u * (A.test i).path.rate l u) ≤
          6 * (A.test i).path.rate r u := by
  obtain ⟨leading, leadClock, hbase, hleading⟩ := exists_dependent_leading_rate_threshold_clockWithin base clock
  obtain ⟨δ, hδ, hcoeff⟩ := exists_coefficient_tail_tolerance F.coefficient
  let far := enlargeCoupledFarThresholdClockFree leading (-Real.log δ)
  refine ⟨far, leadClock.enlargeClockFree _, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i r u hu hready hr
  obtain ⟨child, _, hpositive, hbefore⟩ := F.leading r hr
  have hgap (l : Fin m) (hl : child < l) : -Real.log δ ≤
      (A.test i).path.referenceLog child u - (A.test i).path.referenceLog l u := by
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons child l hl
    have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    simpa only [RateExpression.eval, neg_mul, one_mul, ← sub_eq_add_neg] using h
  have htotal := abs_coefficient_scale_rate_sum_le_leading hu hδ hpositive hbefore
    (hcoeff r child hpositive) hgap
  have hlower := (hleading i r child u hu (raiseComparisonThreshold_ready_base hready)
    hr hpositive hbefore).1
  nlinarith only [htotal, hlower]

/-- The Taylor and rate estimate retains the anchor-clock allowance. -/
theorem exists_dependent_rate_power_budget_threshold_clockWithin (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (r owner : Fin m) (s : ℕ) (u : ℝ),
        (A.test i).geometry.commonStart < u → far.threshold.Ready (A.test i).path u →
        r ∉ Set.range F.freeNode → owner.val ≤ r.val + 1 →
        (∑ l, |F.coefficient r l| * (A.test i).path.scale l u *
          (A.test i).path.rate l u ^ (s + 1)) ≤
          6 * (A.test i).path.rate r u * (A.test i).path.rate owner u ^ s := by
  obtain ⟨far, farClock, hbase, hbudget⟩ := exists_dependent_derivative_budget_threshold_clockWithin base clock
  exact ⟨far, farClock, hbase, fun i r owner s u hu hready hr howner =>
    dependent_rate_power_sum_le hu howner (hbudget i r u hu hready hr) s⟩

/-- The Taylor and rate estimate retains the anchor-clock allowance. -/
theorem exists_free_exp_own_rate_derivative_threshold_clockWithin (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (t : Fin k) (s : ℕ) (z : ℂ), (A.test i).geometry.commonStart < z.re →
        far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + 1 / (32 * (A.test i).path.rate (F.freeNode t) z.re) < z.re →
        |z.im| ≤ 1 / (32 * (A.test i).path.rate (F.freeNode t) z.re) →
        ‖iteratedDeriv s (fun w => Complex.exp ((A.test i).path.freeLog w t)) z‖ ≤
          s.factorial * Real.exp ((A.test i).path.referenceLog (F.freeNode t) z.re + 2) *
            (32 * (A.test i).path.rate (F.freeNode t) z.re) ^ s := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨ray, rayClock, hclock, hfloor⟩ := exists_coupled_threshold_real_floor_clockWithin base clock (T + 1)
  let epsBound : ℝ := ∑ j, Q.epsilon j
  have heps (j : Fin m) : Q.epsilon j ≤ epsBound :=
    Finset.single_le_sum (fun l _ => (Q.epsilon_positive l).le) (Finset.mem_univ j)
  have hepsNonneg : 0 ≤ epsBound := Finset.sum_nonneg fun j _ => (Q.epsilon_positive j).le
  let level := max 1 (2 * A.commonBound * epsBound + 2)
  let far := enlargeCoupledFarThresholdClockFree ray level
  refine ⟨far, rayClock.enlargeClockFree _, fun i u h => hclock i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i t s z hstart hready hmargin hheight
  let j := F.freeNode t
  let radius := 1 / (32 * (A.test i).path.rate j z.re)
  have hrate : 1 ≤ (A.test i).path.rate j z.re := by
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons j
    have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    exact (le_max_left _ _).trans h
  have hratePos : 0 < (A.test i).path.rate j z.re := zero_lt_one.trans_le hrate
  have hradius : 0 < radius := by dsimp only [radius]; positivity
  have hradiusSmall : radius ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have htime := hfloor i z.re ((A.test i).geometry.path_start.trans_lt hstart).le
    (raiseComparisonThreshold_ready_base hready)
  have hleft : (A.test i).geometry.commonStart < z.re - radius := by
    change (A.test i).geometry.commonStart + radius < z.re at hmargin
    linarith
  have herror (v : ℝ) (hv : v ∈ Icc (z.re - radius) (z.re + radius)) :
      (A.test i).geometry.error.value v ≤ 1 :=
    (A.geometry_error_bound i v ((A.test i).cut_lt_of_commonStart_lt (hleft.trans_le hv.1)).le).trans
      (hT v (by linarith only [htime, hradiusSmall, hv.1])).le
  have hsmall : radius ≤ 1 / (2 * (A.test i).path.rate j z.re) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hvariation := reference_log_and_gaps_local_variation (A.test i).geometry j
    hradius.le hleft herror hsmall
  have hpay : 2 * (A.test i).path.rate j z.re * radius = 1 / 16 := by
    dsimp only [radius]; field_simp; ring
  have hlog : 2 * A.commonBound * epsBound + 2 ≤ (A.test i).path.referenceLog j z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons j
    have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    exact (le_max_right _ _).trans h
  apply norm_iteratedDeriv_free_exp_le_of_local_bounds (A.test i).geometry t s hstart hmargin herror
    (hheight := hheight)
  intro v hv
  have hvstart := hleft.trans_le hv.1
  have hvroom : ((A.test i).geometry.room true j).start < v := by
    rwa [(A.test i).geometry.common_start]
  have href : 2 * A.commonBound * epsBound ≤ (A.test i).path.referenceLog j v := by
    have h := (abs_le.mp (hvariation v hv).1).1
    linarith only [hlog, h, hpay]
  have hepsMember : (A.test i).geometry.epsilon j ≤ epsBound := by
    rw [Q.epsilon_fixed i j]
    exact heps j
  have hproduct := mul_le_mul hepsMember (A.geometry_bound i)
    (A.test i).geometry.constant_positive.le hepsNonneg
  have hdiv : 2 * (A.test i).geometry.epsilon j ≤
      (A.test i).path.referenceLog j v / (A.test i).geometry.constant :=
    (le_div_iff₀ (A.test i).geometry.constant_positive).mpr (by nlinarith only [hproduct, href])
  exact hdiv.trans ((A.test i).geometry.real_rate_bounds true j j v hvroom).1

set_option maxHeartbeats 14000000 in
/-- The Taylor and rate estimate retains the anchor-clock allowance. -/
theorem exists_free_exp_quadratic_taylor_threshold_clockWithin (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (t : Fin k) (z : ℂ), (A.test i).geometry.commonStart < z.re →
        far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + 1 / (32 * (A.test i).path.rate (F.freeNode t) z.re) < z.re →
        |z.im| ≤ 1 / (32 * (A.test i).path.rate (F.freeNode t) z.re) →
        ‖Complex.exp ((A.test i).path.freeLog z t) - ((A.test i).path.scale (F.freeNode t) z.re : ℂ) -
          Complex.I * (z.im : ℂ) *
            (((A.test i).path.scale (F.freeNode t) z.re * (A.test i).path.rate (F.freeNode t) z.re : ℝ) : ℂ)‖ ≤
          (2048 * Real.exp 2) * z.im ^ 2 * (A.test i).path.scale (F.freeNode t) z.re *
            (A.test i).path.rate (F.freeNode t) z.re ^ 2 := by
  obtain ⟨derivative, derivativeClock, hbase, hderivative⟩ := exists_free_exp_own_rate_derivative_threshold_clockWithin Q base clock
  obtain ⟨geometry, geometryClock, hgeometryBase, hgeometry⟩ :=
    exists_coupled_threshold_error_and_height_clockWithin derivative derivativeClock zero_lt_one
  let epsBound : ℝ := ∑ j, Q.epsilon j
  let far := enlargeCoupledFarThresholdClockFree geometry (2 * epsBound)
  refine ⟨far, geometryClock.enlargeClockFree _, fun i u h => hbase i u (hgeometryBase i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i t z hstart hready hmargin hheight
  let j := F.freeNode t
  let f : ℂ → ℂ := fun w => Complex.exp ((A.test i).path.freeLog w t)
  have hpath := (A.test i).geometry.path_start.trans_lt hstart
  have hreadyGeometry := raiseComparisonThreshold_ready_base hready
  have hreadyDerivative := hgeometryBase i z.re hreadyGeometry
  have herror := (hgeometry i z.re hreadyGeometry hstart).1
  have hrate := (A.test i).geometry.rates_positive true j z.re (by
    rwa [(A.test i).geometry.common_start])
  have hepsilon : 2 * (A.test i).geometry.epsilon j ≤ (A.test i).path.rate j z.re := by
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons j
    have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    have heps : Q.epsilon j ≤ epsBound :=
      Finset.single_le_sum (fun l _ => (Q.epsilon_positive l).le) (Finset.mem_univ j)
    rw [Q.epsilon_fixed i j]
    linarith only [h, heps]
  have hsides (sign : Bool) := side_height_gt_quarter_reciprocal_rate
    (A.test i).geometry sign j hstart herror hepsilon
  have hsmall : 1 / (32 * (A.test i).path.rate j z.re) < 1 / (4 * (A.test i).path.rate j z.re) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hpoint (w : ℂ) (hw : w ∈ segment ℝ (z.re : ℂ) z) : w.re = z.re ∧
      w ∈ (A.test i).path.domain := by
    obtain ⟨hre, him⟩ := vertical_segment_bounds hw
    have hbound := him.trans_lt (hheight.trans_lt hsmall)
    have hcoupled : w ∈ fullCoupledDomain (A.test i).geometry j := by
      apply outerSideStrip_subset_fullCoupledDomain (A.test i).geometry j
      refine ⟨by rwa [hre], ?_, ?_⟩
      · rw [hre]
        linarith only [(abs_lt.mp hbound).1, hsides false]
      · rw [hre]
        exact (abs_lt.mp hbound).2.trans (hsides true)
    obtain ⟨sign, a, _, hband, _⟩ := hcoupled
    exact ⟨hre, (A.test i).geometry.path_domain sign a hband⟩
  have han (w : ℂ) (hw : w ∈ segment ℝ (z.re : ℂ) z) : AnalyticAt ℂ f w :=
    (analyticAt_pi_iff.mp ((A.test i).path.freeLog_analytic w (hpoint w hw).2) t).cexp
  have hsecond (w : ℂ) (hw : w ∈ segment ℝ (z.re : ℂ) z) :
      ‖iteratedDeriv 2 f w‖ ≤ (2048 * Real.exp 2) *
        (A.test i).path.scale j z.re * (A.test i).path.rate j z.re ^ 2 := by
    have hre := (hpoint w hw).1
    have him := (vertical_segment_bounds hw).2.trans hheight
    have h := hderivative i t 2 w (by rwa [hre]) (by rwa [hre]) (by rwa [hre]) (by rwa [hre])
    rw [hre] at h
    have heq : (2 : ℕ).factorial * Real.exp ((A.test i).path.referenceLog j z.re + 2) *
        (32 * (A.test i).path.rate j z.re) ^ 2 =
        (2048 * Real.exp 2) * (A.test i).path.scale j z.re * (A.test i).path.rate j z.re ^ 2 := by
      rw [Real.exp_add]
      norm_num [FreePath.scale]
      ring
    exact h.trans_eq heq
  have hM : 0 ≤ (2048 * Real.exp 2) *
      (A.test i).path.scale j z.re * (A.test i).path.rate j z.re ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (sq_nonneg _)
  have h := norm_complex_linear_remainder_le hM han hsecond
  dsimp only [f] at h
  rw [free_exp_eq_reference_on_real (A.test i).path t hpath,
    (hasDerivAt_free_exp_on_real (A.test i).path t hpath).deriv] at h
  have hdiff : z - (z.re : ℂ) = Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp
  rw [hdiff, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, sq_abs] at h
  exact h.trans_eq (by ring)

set_option maxHeartbeats 14000000 in
/-- The Taylor and rate estimate retains the anchor-clock allowance. -/
theorem exists_band_scale_quadratic_taylor_threshold_clockWithin (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (j r : Fin m) (z : ℂ), j ≤ p → p ≤ r →
        z ∈ ((A.test i).geometry.room sign j).domain → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        |z.im| ≤ 1 / (32 * (A.test i).path.rate p z.re) →
        ‖((A.test i).geometry.determination sign j).scale r z - ((A.test i).path.scale r z.re : ℂ) -
          Complex.I * (z.im : ℂ) *
            (((A.test i).path.scale r z.re * (A.test i).path.rate r z.re : ℝ) : ℂ)‖ ≤
          ((8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2)) * z.im ^ 2 *
            (A.test i).path.scale r z.re * (A.test i).path.rate r z.re ^ 2 +
          (rawScaleTaylorError A).value z.re * |z.im| * (A.test i).path.scale r z.re *
            (A.test i).path.rate r z.re := by
  obtain ⟨free, freeClock, hbase, hfree⟩ := exists_free_exp_quadratic_taylor_threshold_clockWithin Q base clock
  obtain ⟨budget, budgetClock, hfreeReady, hbudget⟩ := exists_dependent_derivative_budget_threshold_clockWithin free freeClock
  obtain ⟨far, farClock, hbudgetReady, hgeometry⟩ := exists_coupled_threshold_error_and_height_clockWithin budget budgetClock zero_lt_one
  refine ⟨far, farClock, fun i u h => hbase i u (hfreeReady i u (hbudgetReady i u h)), ?_⟩
  intro i sign j r z hj hr hz hready hmargin hheight
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hgeom := hgeometry i z.re hready hu
  have hbudgetCenter := hbudgetReady i z.re hready
  have hfreeCenter := hfreeReady i z.re hbudgetCenter
  have hrate (l : Fin m) : 0 < (A.test i).path.rate l z.re :=
    (A.test i).geometry.rates_positive sign l z.re (by rwa [(A.test i).geometry.common_start])
  have horder (l : Fin m) (hl : p ≤ l) : (A.test i).path.rate l z.re ≤ (A.test i).path.rate p z.re := by
    rcases eq_or_lt_of_le hl with heq | hlt
    · rw [heq]
    · exact ((A.test i).geometry.real_rate_order sign j p l z.re hz.1 hlt).le
  have hownHeight (l : Fin m) (hl : p ≤ l) :
      |z.im| ≤ 1 / (32 * (A.test i).path.rate l z.re) :=
    hheight.trans (one_div_le_one_div_of_le (mul_pos (by norm_num) (hrate l)) (by linarith only [horder l hl]))
  have hunitHeight (l : Fin m) (hl : p ≤ l) : |z.im * (A.test i).path.rate l z.re| ≤ 1 := by
    rw [abs_mul, abs_of_pos (hrate l)]
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 32) (hrate l))).mp (hownHeight l hl)
    nlinarith only [h, mul_nonneg (abs_nonneg z.im) (hrate l).le]
  have hownMargin (l : Fin m) :
      (A.test i).geometry.commonStart + 1 / (32 * (A.test i).path.rate l z.re) < z.re := by
    have hfloor := mul_le_mul_of_nonneg_left
      (path_rate_ge_exp_of_common_start (A.test i).geometry l hu) (Real.exp_pos (-z.re)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hfloor
    have hinv : 1 / (32 * (A.test i).path.rate l z.re) ≤ Real.exp (-z.re) / 32 := by
      apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 32) (hrate l))).mpr
      nlinarith only [hfloor]
    linarith only [hinv, hmargin]
  let δ : ℝ := ((R.taylorOrder + 2 : ℝ) * A.commonBound) * Real.exp (-z.re)
  have hδ : 0 ≤ δ := by
    have hA := A.commonBound_positive
    dsimp only [δ]
    positivity
  have hpay (l : Fin m) : (R.taylorOrder + 2 : ℝ) * A.commonBound ≤ δ * (A.test i).path.rate l z.re := by
    calc
      _ = δ * Real.exp z.re := by
        dsimp only [δ]
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (path_rate_ge_exp_of_common_start (A.test i).geometry l hu) hδ
  have hbackground (l : Fin m) (_hl : p ≤ l) :
      ‖((A.test i).geometry.determination sign j).background z l -
        ((A.test i).path.referenceBackground z.re l : ℂ) - Complex.I * (z.im : ℂ) *
          ((deriv (fun u : ℝ => (A.test i).path.referenceBackground u l) z.re : ℝ) : ℂ)‖ ≤
        δ * |z.im| * (A.test i).path.rate l z.re := by
    have h := (norm_band_background_linear_remainder_le i sign j l hz
      (hgeom.2 sign j z rfl hz)).trans
      (mul_le_mul_of_nonneg_right (hpay l) (abs_nonneg z.im))
    exact h.trans_eq (by ring)
  have hK : (1 : ℝ) ≤ 2048 * Real.exp 2 := by
    have h := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [h]
  have hraw := norm_band_scale_linear_remainder_le_of_free_bounds hj hz hgeom.1 hunitHeight hK hδ
    (fun t ht => hfree i t z hu hfreeCenter (hownMargin _) (hownHeight _ ht))
    (fun l _hl hdep => hbudget i l z.re hu hbudgetCenter hdep) hbackground r hr
  simpa only [δ, rawScaleTaylorError, mul_assoc] using hraw

/-- The Taylor and rate estimate retains the anchor-clock allowance. -/
theorem exists_proxy_scale_quadratic_taylor_threshold_clockWithin (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (r : Fin m) (z : ℂ), p ≤ r → z ∈ B.domain i →
        far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        |z.im| ≤ 1 / (32 * (A.test i).path.rate p z.re) →
        ‖B.scale i r z - ((A.test i).path.scale r z.re : ℂ) -
          Complex.I * (z.im : ℂ) *
            (((A.test i).path.scale r z.re * (A.test i).path.rate r z.re : ℝ) : ℂ)‖ ≤
          ((8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2)) * z.im ^ 2 *
            (A.test i).path.scale r z.re * (A.test i).path.rate r z.re ^ 2 +
          (rawScaleTaylorError A).value z.re * |z.im| * (A.test i).path.scale r z.re *
            (A.test i).path.rate r z.re + B.error.value z.re := by
  obtain ⟨far, farClock, hbase, hraw⟩ := exists_band_scale_quadratic_taylor_threshold_clockWithin Q base clock
  refine ⟨far, farClock, hbase, ?_⟩
  intro i r z hr hz hready hmargin hheight
  have h := norm_proxy_scale_sub_le_of_band_bounds B hr hz
    (t := ((A.test i).path.scale r z.re : ℂ) + Complex.I * (z.im : ℂ) *
      (((A.test i).path.scale r z.re * (A.test i).path.rate r z.re : ℝ) : ℂ))
    (fun sign j hj hband => by
      simpa only [sub_add_eq_sub_sub] using hraw i sign j r z hj hr hband hready hmargin hheight)
  simpa only [sub_add_eq_sub_sub] using h

/-- The Taylor and rate estimate retains the anchor-clock allowance. -/
theorem exists_proxy_dependent_quadratic_taylor_threshold_clockWithin (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (r : Fin m) (z : ℂ), p.val ≤ r.val + 1 → r ∉ Set.range F.freeNode →
        z ∈ B.domain i → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        |z.im| ≤ 1 / (32 * (A.test i).path.rate p z.re) →
        ‖B.logarithm i r z - ((A.test i).path.referenceLog r z.re : ℂ) -
          Complex.I * (z.im : ℂ) * ((A.test i).path.rate r z.re : ℂ)‖ ≤
          6 * ((8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2)) * z.im ^ 2 *
            (A.test i).path.rate r z.re * (A.test i).path.rate p z.re +
          6 * (rawScaleTaylorError A).value z.re * |z.im| * (A.test i).path.rate r z.re +
          B.error.value z.re * (∑ l, |F.coefficient r l|) + |z.im| * A.commonBound +
          (remainderBackgroundError B).value z.re := by
  obtain ⟨scale, scaleClock, hbase, hscale⟩ := exists_proxy_scale_quadratic_taylor_threshold_clockWithin B Q base clock
  obtain ⟨far, farClock, hscaleReady, hbudget⟩ := exists_dependent_rate_power_budget_threshold_clockWithin scale scaleClock
  refine ⟨far, farClock, fun i u h => hbase i u (hscaleReady i u h), ?_⟩
  intro i r z hindex hr hz hready hmargin hheight
  have hu : (A.test i).geometry.commonStart < z.re := by
    obtain ⟨sign, hsign⟩ := hz
    obtain ⟨j, _, hband, _⟩ := (B.narrowing i).coupled_subset sign hsign
    simpa only [(A.test i).geometry.common_start] using hband.1
  have hfirst := hbudget i r p 0 z.re hu hready hr hindex
  simp only [Nat.zero_add, pow_one, pow_zero, mul_one] at hfirst
  have hsecond := hbudget i r p 1 z.re hu hready hr hindex
  simp only [Nat.reduceAdd, pow_one] at hsecond
  have hK : 0 ≤ (8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2) := by positivity
  exact norm_proxy_dependent_weighted_linearization_le B hindex hr hz hu hK
    ((rawScaleTaylorError A).nonnegative z.re) hfirst hsecond (fun l hl =>
      hscale i l z (by change p.val ≤ l.val; change r.val < l.val at hl; omega)
        hz (hscaleReady i z.re hready) hmargin hheight)

#print axioms exists_dependent_leading_rate_threshold_clockWithin
#print axioms exists_dependent_derivative_budget_threshold_clockWithin
#print axioms exists_dependent_rate_power_budget_threshold_clockWithin
#print axioms exists_free_exp_own_rate_derivative_threshold_clockWithin
#print axioms exists_free_exp_quadratic_taylor_threshold_clockWithin
#print axioms exists_band_scale_quadratic_taylor_threshold_clockWithin
#print axioms exists_proxy_scale_quadratic_taylor_threshold_clockWithin
#print axioms exists_proxy_dependent_quadratic_taylor_threshold_clockWithin

end Hilbert16.CleanRoom
