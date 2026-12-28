import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.VerticalLog
import Hilbert16.Separation.BackgroundSensitivity
/-! # A rate-weighted real displacement of a retained scale -/

noncomputable section

namespace Hilbert16.OneRateLayers.PrefixLeadModulus

open Set Hilbert16.Blueprint Hilbert16.Separation

/-- The real exponential displacement contains a first-order real error
and a quadratic phase error. -/
theorem scale_real_displacement {ℓ : ℂ} {L e v Λ : ℝ}
    (he : 0 ≤ e) (hv : 0 ≤ v) (hΛ : 0 ≤ Λ)
    (hcoarse : |ℓ.re - L| ≤ e) (hreal : |ℓ.re - L| ≤ v * e * Λ)
    (hphase : |ℓ.im| ≤ v * (1 + e) * Λ) :
    |(Complex.exp ℓ).re - Real.exp L| ≤
      v * Real.exp L * Λ * (Real.exp e * e + (1 + e) ^ 2 * v * Λ / 2) := by
  have hexp : |Real.exp ℓ.re - Real.exp L| ≤ Real.exp (L + e) * |ℓ.re - L| := by
    have h := norm_exp_sub_exp_le_of_re_le
      (x := (ℓ.re : ℂ)) (y := (L : ℂ)) (R := L + e)
      (by simp only [Complex.ofReal_re]; linarith [(abs_le.mp hcoarse).2])
      (by simp only [Complex.ofReal_re]; linarith)
    simpa only [← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using h
  have hcos : |Real.cos ℓ.im - 1| ≤ ℓ.im ^ 2 / 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
    linarith [Real.one_sub_sq_div_two_le_cos (x := ℓ.im)]
  have hsq : ℓ.im ^ 2 ≤ (v * (1 + e) * Λ) ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg ℓ.im) (by positivity)).mpr hphase
    simpa only [sq_abs] using h
  have hfirst : |(Real.exp ℓ.re - Real.exp L) * Real.cos ℓ.im| ≤
      Real.exp (L + e) * (v * e * Λ) := by
    rw [abs_mul]
    calc _ ≤ |Real.exp ℓ.re - Real.exp L| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ ≤ Real.exp (L + e) * (v * e * Λ) := by
          rw [mul_one]
          exact hexp.trans (mul_le_mul_of_nonneg_left hreal (Real.exp_pos _).le)
  have hsecond : |Real.exp L * (Real.cos ℓ.im - 1)| ≤
      Real.exp L * (v * (1 + e) * Λ) ^ 2 / 2 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hθ : ℓ.im ^ 2 / 2 ≤ (v * (1 + e) * Λ) ^ 2 / 2 := by linarith
    have h := mul_le_mul_of_nonneg_left (hcos.trans hθ) (Real.exp_pos L).le
    exact h.trans_eq (by ring)
  have heq : (Complex.exp ℓ).re - Real.exp L =
      (Real.exp ℓ.re - Real.exp L) * Real.cos ℓ.im +
        Real.exp L * (Real.cos ℓ.im - 1) := by rw [Complex.exp_re]; ring
  rw [heq]
  calc _ ≤ |(Real.exp ℓ.re - Real.exp L) * Real.cos ℓ.im| +
        |Real.exp L * (Real.cos ℓ.im - 1)| := abs_add_le _ _
    _ ≤ Real.exp (L + e) * (v * e * Λ) +
        Real.exp L * (v * (1 + e) * Λ) ^ 2 / 2 := add_le_add hfirst hsecond
    _ = _ := by rw [Real.exp_add]; ring

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {R : PacketRequest m n k b} {ι : Type}

/-- On a nonnegative lateral room, integrating the real logarithm gives a
scale displacement weighted by that scale's own real rate. -/
theorem retained_scale_real_displacement (E : FlagChartExtension C)
    (T : ControlledPacketTests F b R ι) (hrooms : ∀ t, ChartTestRooms E (T.test t))
    (t : ι) {sign : Bool} {j l : Fin m} {z : ℂ} (hjl : j ≤ l)
    (hz : z ∈ ((T.test t).geometry.room sign j).domain)
    (hheight : 0 ≤ signedHeight sign z) :
    |(((T.test t).geometry.determination sign j).scale l z).re -
        (T.test t).path.scale l z.re| ≤
      |z.im| * (T.test t).path.scale l z.re * (T.test t).path.rate l z.re *
        (Real.exp ((T.test t).geometry.error.value z.re) *
            (T.test t).geometry.error.value z.re +
          (1 + (T.test t).geometry.error.value z.re) ^ 2 *
            |z.im| * (T.test t).path.rate l z.re / 2) := by
  let G := (T.test t).geometry
  let P := (T.test t).path
  have habs : |z.im| = signedHeight sign z := by
    cases sign
    · simp only [signedHeight, lateralSign, Bool.false_eq_true, ite_false, neg_one_mul] at hheight ⊢
      exact abs_of_nonpos (by linarith)
    · simp only [signedHeight, lateralSign, ite_true, one_mul] at hheight ⊢
      exact abs_of_nonneg hheight
  have hr : 0 < P.rate l z.re :=
    G.rates_positive sign l z.re (by
      rw [G.common_start]
      simpa only [(T.test t).geometry.common_start] using hz.1)
  have hreal := vertical_log_real_loss E T hrooms t hjl hz hheight
  rw [← habs] at hreal
  have him := G.angular_imaginary sign j l z hjl hz
  have hphase : |((G.determination sign j).logarithm l z).im| ≤
      |z.im| * (1 + G.error.value z.re) * P.rate l z.re := by
    have h := abs_le.mp him
    rw [abs_le]
    have hi1 := le_abs_self z.im
    have hi2 := neg_abs_le z.im
    have hp1 := mul_le_mul_of_nonneg_right hi1 hr.le
    have hp2 := mul_le_mul_of_nonneg_right hi2 hr.le
    constructor <;> nlinarith
  exact scale_real_displacement (G.error.nonnegative _) (abs_nonneg _) hr.le
    (G.angular_real sign j l z hjl hz) hreal hphase

end Hilbert16.OneRateLayers.PrefixLeadModulus
