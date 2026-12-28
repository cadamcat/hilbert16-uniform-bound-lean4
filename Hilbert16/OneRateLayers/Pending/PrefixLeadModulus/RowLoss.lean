import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.ScaleVariation
import Hilbert16.Separation.RawScaleTaylor
/-! # Real variation of an earlier dependent logarithm -/

noncomputable section

namespace Hilbert16.OneRateLayers.PrefixLeadModulus

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {R : PacketRequest m n k b} {ι : Type}

/-- An exact earlier row inherits the retained children's rate-weighted
displacement. Only a linear background error is needed. -/
theorem leading_log_real_loss (E : FlagChartExtension C)
    (T : ControlledPacketTests F b R ι) (hrooms : ∀ t, ChartTestRooms E (T.test t))
    (t : ι) {sign : Bool} {j r s : Fin m} {z : ℂ}
    (hr : r ∉ Set.range F.freeNode) (hjs : j ≤ s)
    (hzero : ∀ l, l < s → F.coefficient r l = 0)
    (hz : z ∈ ((T.test t).geometry.room sign j).domain)
    (hheight : 0 ≤ signedHeight sign z) (hv : |z.im| ≤ 1)
    (hbudget : (∑ l, |F.coefficient r l| * (T.test t).path.scale l z.re *
      (T.test t).path.rate l z.re) ≤ 6 * (T.test t).path.rate r z.re) :
    |(((T.test t).geometry.determination sign j).logarithm r z).re -
        (T.test t).path.referenceLog r z.re| ≤
      6 * |z.im| * (T.test t).path.rate r z.re *
        (Real.exp ((T.test t).geometry.error.value z.re) *
            (T.test t).geometry.error.value z.re +
          (1 + (T.test t).geometry.error.value z.re) ^ 2 *
            |z.im| * (T.test t).path.rate s z.re / 2) +
        (R.taylorOrder + 2 : ℝ) * T.commonBound * |z.im| := by
  let G := (T.test t).geometry
  let P := (T.test t).path
  let D := G.determination sign j
  let e := G.error.value z.re
  let Q := Real.exp e * e + (1 + e) ^ 2 * |z.im| * P.rate s z.re / 2
  have hu : G.commonStart < z.re := by
    simpa only [(T.test t).geometry.common_start] using hz.1
  have hrate : ∀ l, 0 < P.rate l z.re := fun l =>
    G.rates_positive sign l z.re (by rwa [G.common_start])
  have he : 0 ≤ e := G.error.nonnegative _
  have hrs := hrate s
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hterm : ∀ l : Fin m,
      |F.coefficient r l| * |(D.scale l z).re - P.scale l z.re| ≤
        (|F.coefficient r l| * P.scale l z.re * P.rate l z.re) * (|z.im| * Q) := by
    intro l
    by_cases hls : l < s
    · simp [hzero l hls]
    · have hsl : s ≤ l := le_of_not_gt hls
      have hrate' : P.rate l z.re ≤ P.rate s z.re := by
        rcases eq_or_lt_of_le hsl with rfl | hlt
        · exact le_rfl
        · exact (G.real_rate_order sign j s l z.re hz.1 hlt).le
      have hdis := retained_scale_real_displacement E T hrooms t (hjs.trans hsl) hz hheight
      have hfactor : Real.exp e * e + (1 + e) ^ 2 * |z.im| * P.rate l z.re / 2 ≤ Q := by
        dsimp [Q]
        have h := mul_le_mul_of_nonneg_left hrate' (mul_nonneg (sq_nonneg (1 + e)) (abs_nonneg z.im))
        linarith
      have hdis' : |(D.scale l z).re - P.scale l z.re| ≤
          |z.im| * P.scale l z.re * P.rate l z.re * Q :=
        hdis.trans (mul_le_mul_of_nonneg_left hfactor (by
          exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (hrate l).le))
      have h := mul_le_mul_of_nonneg_left hdis' (abs_nonneg (F.coefficient r l))
      exact h.trans_eq (by ring)
  have hsum : |∑ l, F.coefficient r l * ((D.scale l z).re - P.scale l z.re)| ≤
      6 * |z.im| * P.rate r z.re * Q := by
    calc _ ≤ ∑ l, |F.coefficient r l * ((D.scale l z).re - P.scale l z.re)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, (|F.coefficient r l| * P.scale l z.re * P.rate l z.re) * (|z.im| * Q) := by
          simp only [abs_mul]
          exact Finset.sum_le_sum fun l _ => hterm l
      _ = (∑ l, |F.coefficient r l| * P.scale l z.re * P.rate l z.re) * (|z.im| * Q) := by
          rw [Finset.sum_mul]
      _ ≤ (6 * P.rate r z.re) * (|z.im| * Q) :=
          mul_le_mul_of_nonneg_right hbudget (mul_nonneg (abs_nonneg _) hQ)
      _ = _ := by ring
  have hb : |(D.background z r).re - P.referenceBackground z.re r| ≤
      (R.taylorOrder + 2 : ℝ) * T.commonBound * |z.im| := by
    have h := norm_band_background_linear_remainder_le (A := T) t sign j r hz hv
    have hre := (Complex.abs_re_le_norm _).trans h
    simpa only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, mul_zero] using hre
  have hidentity : (D.logarithm r z).re - P.referenceLog r z.re =
      (∑ l, F.coefficient r l * ((D.scale l z).re - P.scale l z.re)) +
        ((D.background z r).re - P.referenceBackground z.re r) := by
    rw [D.dependency_identity z (G.domain_inside sign j hz) r hr,
      P.dependent_agreement r z.re (G.path_start.trans_lt hu) hr]
    simp only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, BandDetermination.scale,
      FreePath.scale, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hidentity]
  exact (abs_add_le _ _).trans (add_le_add hsum hb)

end Hilbert16.OneRateLayers.PrefixLeadModulus
