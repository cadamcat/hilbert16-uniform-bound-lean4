import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CoupledSlices
import Hilbert16.Separation.DerivativeBudget
import Hilbert16.Separation.FirstChildRealTaylor
import Hilbert16.Separation.FreeScaleDisks
import Hilbert16.Separation.FreeScaleTaylor
import Hilbert16.Separation.LeadingRates
import Hilbert16.Separation.QuadraticBackground
import Hilbert16.Separation.RawScaleTaylor
import Hilbert16.Separation.ReciprocalDisks
/-!
Pointwise quadratic Taylor estimates at a single point after the common start,
with explicit numerical hypotheses in place of a threshold: a left margin of
one reciprocal own rate, small angular error nearby, and large reference
logarithms, rates and gaps. With Taylor order at least one there is no first
order real error, and the dependent real logarithm of a node whose leading
child is far below the outer index is its reference up to a quadratic amount.
Source: §3, lines 640–655 and 959–1001.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Pointwise quadratic Taylor estimate for an original free exponential at
its own rate. -/
theorem free_exp_quadratic_taylor_point (Q : CoupledQuantitativeControl G) {i : ι} (t : Fin k)
    {z : ℂ} (hstart : (A.test i).geometry.commonStart < z.re)
    (hmargin : (A.test i).geometry.commonStart +
      1 / (32 * (A.test i).path.rate (F.freeNode t) z.re) < z.re)
    (herrorNear : ∀ v ∈ Icc (z.re - 1) (z.re + 1), (A.test i).geometry.commonStart < v →
      (A.test i).geometry.error.value v ≤ 1)
    (hlog : 2 * A.commonBound * (∑ j, Q.epsilon j) + 2 ≤
      (A.test i).path.referenceLog (F.freeNode t) z.re)
    (hrate1 : 1 ≤ (A.test i).path.rate (F.freeNode t) z.re)
    (hheight : |z.im| ≤ 1 / (32 * (A.test i).path.rate (F.freeNode t) z.re)) :
    ‖Complex.exp ((A.test i).path.freeLog z t) - ((A.test i).path.scale (F.freeNode t) z.re : ℂ) -
      Complex.I * (z.im : ℂ) *
        (((A.test i).path.scale (F.freeNode t) z.re *
          (A.test i).path.rate (F.freeNode t) z.re : ℝ) : ℂ)‖ ≤
      (2048 * Real.exp 2) * z.im ^ 2 * (A.test i).path.scale (F.freeNode t) z.re *
        (A.test i).path.rate (F.freeNode t) z.re ^ 2 := by
  let j := F.freeNode t
  let epsBound : ℝ := ∑ j, Q.epsilon j
  have heps (l : Fin m) : Q.epsilon l ≤ epsBound :=
    Finset.single_le_sum (fun l _ => (Q.epsilon_positive l).le) (Finset.mem_univ l)
  have hepsNonneg : 0 ≤ epsBound := Finset.sum_nonneg fun l _ => (Q.epsilon_positive l).le
  let radius := 1 / (32 * (A.test i).path.rate j z.re)
  have hratePos : 0 < (A.test i).path.rate j z.re := zero_lt_one.trans_le hrate1
  have hradius : 0 < radius := by dsimp only [radius]; positivity
  have hradiusSmall : radius ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have herror (v : ℝ) (hv : v ∈ Icc (z.re - radius) (z.re + radius)) :
      (A.test i).geometry.error.value v ≤ 1 :=
    herrorNear v ⟨by linarith [hv.1], by linarith [hv.2]⟩ (by
      have hm : (A.test i).geometry.commonStart + radius < z.re := hmargin
      linarith [hv.1])
  have hleft : (A.test i).geometry.commonStart < z.re - radius := by
    change (A.test i).geometry.commonStart + radius < z.re at hmargin
    linarith
  have hsmall : radius ≤ 1 / (2 * (A.test i).path.rate j z.re) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hvariation := reference_log_and_gaps_local_variation (A.test i).geometry j
    hradius.le hleft herror hsmall
  have hpay : 2 * (A.test i).path.rate j z.re * radius = 1 / 16 := by
    dsimp only [radius]; field_simp; ring
  have hepsilonNear : ∀ v ∈ Icc (z.re - radius) (z.re + radius),
      2 * (A.test i).geometry.epsilon j ≤ (A.test i).path.rate j v := by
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
  have hderiv (s : ℕ) (w : ℂ) (hwre : w.re = z.re) (hwim : |w.im| ≤ radius) :
      ‖iteratedDeriv s (fun w => Complex.exp ((A.test i).path.freeLog w t)) w‖ ≤
        s.factorial * Real.exp ((A.test i).path.referenceLog j z.re + 2) *
          (32 * (A.test i).path.rate j z.re) ^ s := by
    have h := norm_iteratedDeriv_free_exp_le_of_local_bounds (A.test i).geometry t s
      (z := w) (by rwa [hwre]) (by rwa [hwre]) (by rw [hwre]; exact herror)
      (by rw [hwre]; exact hepsilonNear) (by rwa [hwre])
    rwa [hwre] at h
  have herror0 := herror z.re ⟨by linarith, by linarith⟩
  have hepsilon0 := hepsilonNear z.re ⟨by linarith, by linarith⟩
  have hpath := (A.test i).geometry.path_start.trans_lt hstart
  have hsides (sign : Bool) := side_height_gt_quarter_reciprocal_rate
    (A.test i).geometry sign j hstart herror0 hepsilon0
  have hsmall' : 1 / (32 * (A.test i).path.rate j z.re) < 1 / (4 * (A.test i).path.rate j z.re) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  let f : ℂ → ℂ := fun w => Complex.exp ((A.test i).path.freeLog w t)
  have hpoint (w : ℂ) (hw : w ∈ segment ℝ (z.re : ℂ) z) : w.re = z.re ∧
      w ∈ (A.test i).path.domain := by
    obtain ⟨hre, him⟩ := vertical_segment_bounds hw
    have hbound := him.trans_lt (hheight.trans_lt hsmall')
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
    have h := hderiv 2 w hre him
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

/-- Pointwise leading-child rate comparison for a dependent node, from a large
leading logarithm and speed and large gaps after the leading child. -/
theorem dependent_leading_rate_point {i : ι} {r child : Fin m} {u δ : ℝ}
    (hu : (A.test i).geometry.commonStart < u) (hr : r ∉ Set.range F.freeNode)
    (hpositive : 0 < F.coefficient r child) (hbefore : ∀ l, l < child → F.coefficient r l = 0)
    (hδ : 0 < δ) (hcoeff : ∀ r child, 0 < F.coefficient r child →
      δ * (∑ l, |F.coefficient r l|) ≤ F.coefficient r child / 2)
    (hlog : 1 ≤ (A.test i).path.referenceLog child u)
    (hspeed : 4 * A.commonBound * (1 + ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹|) ≤
      (A.test i).path.rate child u)
    (hgap : ∀ l, child < l → -Real.log δ ≤
      (A.test i).path.referenceLog child u - (A.test i).path.referenceLog l u) :
    F.coefficient r child / 4 *
        ((A.test i).path.scale child u * (A.test i).path.rate child u) ≤
      (A.test i).path.rate r u ∧
    (A.test i).path.rate r u ≤ 2 * F.coefficient r child *
      ((A.test i).path.scale child u * (A.test i).path.rate child u) := by
  classical
  let K : ℝ := 1 + ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹|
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

/-- Pointwise first-derivative budget for a dependent node. -/
theorem dependent_derivative_budget_point {i : ι} {r : Fin m} {u δ : ℝ}
    (hu : (A.test i).geometry.commonStart < u) (hr : r ∉ Set.range F.freeNode)
    (hδ : 0 < δ) (hcoeff : ∀ r child, 0 < F.coefficient r child →
      δ * (∑ l, |F.coefficient r l|) ≤ F.coefficient r child / 2)
    (hlog : ∀ l, 1 ≤ (A.test i).path.referenceLog l u)
    (hspeed : ∀ l, 4 * A.commonBound * (1 + ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹|) ≤
      (A.test i).path.rate l u)
    (hgap : ∀ c l : Fin m, c < l → -Real.log δ ≤
      (A.test i).path.referenceLog c u - (A.test i).path.referenceLog l u) :
    (∑ l, |F.coefficient r l| * (A.test i).path.scale l u * (A.test i).path.rate l u) ≤
      6 * (A.test i).path.rate r u := by
  obtain ⟨child, _, hpositive, hbefore⟩ := F.leading r hr
  have htotal := abs_coefficient_scale_rate_sum_le_leading hu hδ hpositive hbefore
    (hcoeff r child hpositive) (hgap child)
  have hlower := (dependent_leading_rate_point hu hr hpositive hbefore hδ hcoeff (hlog child)
    (hspeed child) (hgap child)).1
  nlinarith only [htotal, hlower]

/-- Pointwise quadratic Taylor estimate for every retained band scale at or
below an owning index, with no first-order term when the Taylor order is at
least one. -/
theorem band_scale_quadratic_point (Q : CoupledQuantitativeControl G)
    (htaylor : 1 ≤ R.taylorOrder) {i : ι} {sign : Bool} {j owner : Fin m} (hj : j ≤ owner)
    {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (herrorNear : ∀ v ∈ Icc (z.re - 1) (z.re + 1), (A.test i).geometry.commonStart < v →
      (A.test i).geometry.error.value v ≤ 1)
    (hmargin : (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re)
    (hheight : |z.im| ≤ 1 / (32 * (A.test i).path.rate owner z.re))
    {δ : ℝ} (hδ : 0 < δ) (hcoeff : ∀ r child, 0 < F.coefficient r child →
      δ * (∑ l, |F.coefficient r l|) ≤ F.coefficient r child / 2)
    (hlog : ∀ l, 2 * A.commonBound * (∑ j, Q.epsilon j) + 2 ≤
      (A.test i).path.referenceLog l z.re)
    (hspeed : ∀ l, 1 + 4 * A.commonBound * (1 + ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹|) ≤
      (A.test i).path.rate l z.re)
    (hgap : ∀ c l : Fin m, c < l → -Real.log δ ≤
      (A.test i).path.referenceLog c z.re - (A.test i).path.referenceLog l z.re) :
    ∀ r : Fin m, owner ≤ r →
      ‖((A.test i).geometry.determination sign j).scale r z - ((A.test i).path.scale r z.re : ℂ) -
        Complex.I * (z.im : ℂ) *
          (((A.test i).path.scale r z.re * (A.test i).path.rate r z.re : ℝ) : ℂ)‖ ≤
        ((8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2 + (R.taylorOrder + 1) * A.commonBound)) *
          z.im ^ 2 * (A.test i).path.scale r z.re * (A.test i).path.rate r z.re ^ 2 := by
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hA := A.commonBound_positive
  have hepsSum : 0 ≤ ∑ j, Q.epsilon j := Finset.sum_nonneg fun l _ => (Q.epsilon_positive l).le
  have hKinv : 0 ≤ ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹| :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have hrate1 (l : Fin m) : 1 ≤ (A.test i).path.rate l z.re := by
    have := hspeed l
    have : 0 ≤ 4 * A.commonBound * (1 + ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹|) := by
      positivity
    linarith
  have hratePos (l : Fin m) : 0 < (A.test i).path.rate l z.re := zero_lt_one.trans_le (hrate1 l)
  have horder (l : Fin m) (hl : owner ≤ l) :
      (A.test i).path.rate l z.re ≤ (A.test i).path.rate owner z.re := by
    rcases eq_or_lt_of_le hl with heq | hlt
    · rw [heq]
    · exact ((A.test i).geometry.real_rate_order sign j owner l z.re hz.1 hlt).le
  have hownHeight (l : Fin m) (hl : owner ≤ l) :
      |z.im| ≤ 1 / (32 * (A.test i).path.rate l z.re) :=
    hheight.trans (one_div_le_one_div_of_le (mul_pos (by norm_num) (hratePos l))
      (by linarith only [horder l hl]))
  have hv1 : |z.im| ≤ 1 := by
    have := hownHeight owner le_rfl
    have hle : 1 / (32 * (A.test i).path.rate owner z.re) ≤ 1 := by
      rw [div_le_one (by have := hratePos owner; positivity)]
      linarith [hrate1 owner]
    linarith
  have hunitHeight (l : Fin m) (hl : owner ≤ l) : |z.im * (A.test i).path.rate l z.re| ≤ 1 := by
    rw [abs_mul, abs_of_pos (hratePos l)]
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 32) (hratePos l))).mp (hownHeight l hl)
    nlinarith only [h, mul_nonneg (abs_nonneg z.im) (hratePos l).le]
  have hownMargin (l : Fin m) :
      (A.test i).geometry.commonStart + 1 / (32 * (A.test i).path.rate l z.re) < z.re := by
    have hfloor := mul_le_mul_of_nonneg_left
      (path_rate_ge_exp_of_common_start (A.test i).geometry l hu) (Real.exp_pos (-z.re)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hfloor
    have hinv : 1 / (32 * (A.test i).path.rate l z.re) ≤ Real.exp (-z.re) / 32 := by
      apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 32) (hratePos l))).mpr
      nlinarith only [hfloor]
    linarith only [hinv, hmargin]
  have herror0 : (A.test i).geometry.error.value z.re ≤ 1 :=
    herrorNear z.re ⟨by linarith, by linarith⟩ hu
  set δb : ℝ := (R.taylorOrder + 1 : ℝ) * A.commonBound * |z.im| with hδb
  have hδb0 : 0 ≤ δb := by positivity
  have hfree (t : Fin k) (ht : owner ≤ F.freeNode t) :=
    free_exp_quadratic_taylor_point Q t hu (hownMargin _) herrorNear (hlog _) (hrate1 _)
      (hownHeight _ ht)
  have hbudget (r : Fin m) (_ : owner ≤ r) (hr : r ∉ Set.range F.freeNode) :=
    dependent_derivative_budget_point hu hr hδ hcoeff
      (fun l => by have := hlog l; have : 0 ≤ 2 * A.commonBound * (∑ j, Q.epsilon j) := by positivity
                   linarith)
      (fun l => by linarith [hspeed l]) hgap
  have hbackground (r : Fin m) (_ : owner ≤ r) :
      ‖((A.test i).geometry.determination sign j).background z r -
        ((A.test i).path.referenceBackground z.re r : ℂ) - Complex.I * (z.im : ℂ) *
          ((deriv (fun u : ℝ => (A.test i).path.referenceBackground u r) z.re : ℝ) : ℂ)‖ ≤
        δb * |z.im| * (A.test i).path.rate r z.re := by
    have h := norm_band_background_quadratic_remainder_le htaylor i sign j r hz hv1
    have heq : δb * |z.im| * (A.test i).path.rate r z.re =
        (R.taylorOrder + 1 : ℝ) * A.commonBound * z.im ^ 2 * (A.test i).path.rate r z.re := by
      rw [hδb, ← sq_abs]; ring
    rw [heq]
    have hc : 0 ≤ (R.taylorOrder + 1 : ℝ) * A.commonBound * z.im ^ 2 := by positivity
    nlinarith [hrate1 r]
  have hmain := norm_band_scale_linear_remainder_le_of_free_bounds hj hz herror0 hunitHeight
    (K₀ := 2048 * Real.exp 2) (by nlinarith [Real.add_one_le_exp (2 : ℝ)]) hδb0 hfree hbudget
    hbackground
  intro r hr
  have h := hmain r hr
  have hc : (0 : ℝ) ≤ (8 * (1 + Real.exp 1)) ^ m := by positivity
  have hS := (Real.exp_pos ((A.test i).path.referenceLog r z.re)).le
  have hterm : ((8 * (1 + Real.exp 1)) ^ m * δb) * |z.im| * (A.test i).path.scale r z.re *
      (A.test i).path.rate r z.re ≤
      ((8 * (1 + Real.exp 1)) ^ m * ((R.taylorOrder + 1 : ℝ) * A.commonBound)) * z.im ^ 2 *
        (A.test i).path.scale r z.re * (A.test i).path.rate r z.re ^ 2 := by
    have heq : ((8 * (1 + Real.exp 1)) ^ m * δb) * |z.im| * (A.test i).path.scale r z.re *
        (A.test i).path.rate r z.re =
        ((8 * (1 + Real.exp 1)) ^ m * ((R.taylorOrder + 1 : ℝ) * A.commonBound)) * z.im ^ 2 *
          (A.test i).path.scale r z.re * (A.test i).path.rate r z.re := by
      rw [hδb, ← sq_abs]; ring
    rw [heq]
    have hnn : 0 ≤ ((8 * (1 + Real.exp 1)) ^ m * ((R.taylorOrder + 1 : ℝ) * A.commonBound)) *
        z.im ^ 2 * (A.test i).path.scale r z.re := by
      unfold FreePath.scale; positivity
    have h1 := hrate1 r
    have : (A.test i).path.rate r z.re ≤ (A.test i).path.rate r z.re ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this hnn
  calc _ ≤ _ := h
    _ ≤ ((8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2)) * z.im ^ 2 *
          (A.test i).path.scale r z.re * (A.test i).path.rate r z.re ^ 2 +
        ((8 * (1 + Real.exp 1)) ^ m * ((R.taylorOrder + 1 : ℝ) * A.commonBound)) * z.im ^ 2 *
          (A.test i).path.scale r z.re * (A.test i).path.rate r z.re ^ 2 := by linarith
    _ = _ := by ring

/-- Pointwise second-order real estimate for a dependent logarithm whose
leading child is the owning index: no first-order real error remains. -/
theorem dependent_log_re_quadratic_point (Q : CoupledQuantitativeControl G)
    (htaylor : 1 ≤ R.taylorOrder) {i : ι} {sign : Bool} {j r σ : Fin m} (hjσ : j ≤ σ)
    (hr : r ∉ Set.range F.freeNode) (hbefore : ∀ l, l < σ → F.coefficient r l = 0)
    {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (herrorNear : ∀ v ∈ Icc (z.re - 1) (z.re + 1), (A.test i).geometry.commonStart < v →
      (A.test i).geometry.error.value v ≤ 1)
    (hmargin : (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re)
    (hheight : |z.im| ≤ 1 / (32 * (A.test i).path.rate σ z.re))
    {δ : ℝ} (hδ : 0 < δ) (hcoeff : ∀ r child, 0 < F.coefficient r child →
      δ * (∑ l, |F.coefficient r l|) ≤ F.coefficient r child / 2)
    (hlog : ∀ l, 2 * A.commonBound * (∑ j, Q.epsilon j) + 2 ≤
      (A.test i).path.referenceLog l z.re)
    (hspeed : ∀ l, 1 + 4 * A.commonBound * (1 + ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹|) ≤
      (A.test i).path.rate l z.re)
    (hgap : ∀ c l : Fin m, c < l → -Real.log δ ≤
      (A.test i).path.referenceLog c z.re - (A.test i).path.referenceLog l z.re) :
    |(((A.test i).geometry.determination sign j).logarithm r z).re -
        (A.test i).path.referenceLog r z.re| ≤
      6 * ((8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2 + (R.taylorOrder + 1) * A.commonBound)) *
          z.im ^ 2 * (A.test i).path.rate r z.re * (A.test i).path.rate σ z.re +
        (R.taylorOrder + 1 : ℝ) * A.commonBound * z.im ^ 2 := by
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  set K := (8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2 + (R.taylorOrder + 1) * A.commonBound)
    with hKdef
  have hK : 0 ≤ K := by have := A.commonBound_positive; positivity
  have hscale := band_scale_quadratic_point Q htaylor hjσ hz herrorNear hmargin hheight hδ hcoeff
    hlog hspeed hgap
  have hrate1 (l : Fin m) : 1 ≤ (A.test i).path.rate l z.re := by
    have := hspeed l
    have : 0 ≤ 4 * A.commonBound * (1 + ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹|) := by
      have := A.commonBound_positive
      have : 0 ≤ ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹| :=
        Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _
      positivity
    linarith
  have hv1 : |z.im| ≤ 1 := by
    have hle : 1 / (32 * (A.test i).path.rate σ z.re) ≤ 1 := by
      rw [div_le_one (by have := hrate1 σ; positivity)]
      linarith [hrate1 σ]
    linarith
  have hbg := abs_band_background_re_sub_reference_le htaylor i sign j r hz hv1
  have h := abs_band_dependent_log_real_error_le_of_scale_bounds (K := K) (ε := 0) hr hz hbefore
    hbg (fun l hl => by
      have := hscale l hl
      simpa only [zero_mul, add_zero] using this)
  have hbudget := dependent_derivative_budget_point hu hr hδ hcoeff
    (fun l => by
      have := hlog l
      have : 0 ≤ 2 * A.commonBound * (∑ j, Q.epsilon j) := by
        have := A.commonBound_positive
        have : 0 ≤ ∑ j, Q.epsilon j := Finset.sum_nonneg fun l _ => (Q.epsilon_positive l).le
        positivity
      linarith)
    (fun l => by linarith [hspeed l]) hgap
  have hpow := dependent_rate_power_sum_le_first_child hu hbefore hbudget 1
  simp only [zero_mul, zero_add, add_zero] at h
  have hpow' : (∑ l, |F.coefficient r l| * (A.test i).path.scale l z.re *
      (A.test i).path.rate l z.re ^ 2) ≤
      6 * (A.test i).path.rate r z.re * (A.test i).path.rate σ z.re := by
    simpa only [pow_one] using hpow
  have hm := mul_le_mul_of_nonneg_left hpow' (mul_nonneg hK (sq_nonneg z.im))
  calc _ ≤ K * z.im ^ 2 * (∑ l, |F.coefficient r l| * (A.test i).path.scale l z.re *
        (A.test i).path.rate l z.re ^ 2) + (R.taylorOrder + 1 : ℝ) * A.commonBound * z.im ^ 2 := h
    _ ≤ _ := by nlinarith

end Hilbert16.Separation

#print axioms Hilbert16.Separation.free_exp_quadratic_taylor_point
#print axioms Hilbert16.Separation.dependent_derivative_budget_point
#print axioms Hilbert16.Separation.band_scale_quadratic_point
#print axioms Hilbert16.Separation.dependent_log_re_quadratic_point
