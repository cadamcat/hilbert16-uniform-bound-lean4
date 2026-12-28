import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.VerticalScale
/-! # Vertical variation of later scales relative to the owning scale -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The real derivative of a retained scale is bounded by its modulus times the sum of the
real and imaginary logarithmic speeds. -/
theorem abs_verticalScaleDerivative_le (G : AngularGeometry P) {sign : Bool} {j l : Fin m}
    (hjl : j ≤ l) {z : ℂ} (hz : z ∈ (G.room sign j).domain) :
    |verticalScaleDerivative G sign j l z| ≤
      Real.exp (P.referenceLog l z.re + G.error.value z.re) *
        ((1 + 2 * G.error.value z.re) * P.rate l z.re) := by
  let f := (G.determination sign j).logarithm l
  have hd : DifferentiableAt ℝ f z :=
    (((G.determination sign j).logarithm_smooth l).contDiffAt
      ((G.determination sign j).domain_open.mem_nhds (G.domain_inside sign j hz))).differentiableAt
      (by simp)
  have hw : fderiv ℝ f z ((lateralSign sign : ℂ) * Complex.I) =
      lateralSign sign • fderiv ℝ f z Complex.I := by
    rw [← Complex.real_smul, ContinuousLinearMap.map_smul]
  have habs : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
  have hwre : |(fderiv ℝ f z ((lateralSign sign : ℂ) * Complex.I)).re| =
      |fderiv ℝ (fun w => (f w).re) z Complex.I| := by
    rw [hw, Complex.smul_re, smul_eq_mul, abs_mul, habs, one_mul, fderiv_re_apply hd]
  have hwim : |(fderiv ℝ f z ((lateralSign sign : ℂ) * Complex.I)).im| =
      |fderiv ℝ (fun w => (f w).im) z Complex.I| := by
    rw [hw, Complex.smul_im, smul_eq_mul, abs_mul, habs, one_mul, fderiv_im_apply hd]
  have hnorm : |verticalScaleDerivative G sign j l z| ≤
      Real.exp (f z).re * (|fderiv ℝ (fun w => (f w).re) z Complex.I| +
        |fderiv ℝ (fun w => (f w).im) z Complex.I|) := by
    have h := Complex.abs_re_le_norm
      (Complex.exp (f z) * fderiv ℝ f z ((lateralSign sign : ℂ) * Complex.I))
    rw [norm_mul, Complex.norm_exp] at h
    calc
      _ ≤ Real.exp (f z).re * ‖fderiv ℝ f z ((lateralSign sign : ℂ) * Complex.I)‖ := h
      _ ≤ Real.exp (f z).re *
          (|(fderiv ℝ f z ((lateralSign sign : ℂ) * Complex.I)).re| +
            |(fderiv ℝ f z ((lateralSign sign : ℂ) * Complex.I)).im|) :=
        mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im _) (Real.exp_pos _).le
      _ = _ := by rw [hwre, hwim]
  have hsp := G.vertical_real_speed sign j l z hjl hz
  have hang := abs_le.mp (G.angular_speed sign j l z hjl hz)
  have hstart : (G.room sign l).start < z.re := by
    rw [G.common_start sign l, ← G.common_start sign j]
    exact hz.1
  have hΛ := (G.rates_positive sign l z.re hstart).le
  have hsum : |fderiv ℝ (fun w => (f w).re) z Complex.I| +
      |fderiv ℝ (fun w => (f w).im) z Complex.I| ≤
      (1 + 2 * G.error.value z.re) * P.rate l z.re := by
    have him : |fderiv ℝ (fun w => (f w).im) z Complex.I| ≤
        P.rate l z.re + G.error.value z.re * P.rate l z.re := by
      rw [abs_le]
      constructor <;> linarith [hang.1, hang.2]
    linarith
  have hexp : Real.exp (f z).re ≤ Real.exp (P.referenceLog l z.re + G.error.value z.re) :=
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp (G.angular_real sign j l z hjl hz)).2])
  exact hnorm.trans (mul_le_mul hexp hsum (by positivity) (Real.exp_pos _).le)

private theorem exp_le_six_fifths {e : ℝ} (he : e ≤ 1 / 10) :
    Real.exp e ≤ 6 / 5 := by
  have h1 := Real.add_one_le_exp (-e)
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos e).le
  have hprod : Real.exp e * Real.exp (-e) = 1 := by rw [← Real.exp_add]; simp
  rw [hprod] at h2
  have h3 := mul_le_mul_of_nonneg_left (show 9 / 10 ≤ -e + 1 by linarith)
    (Real.exp_pos e).le
  linarith

/-- A fixed logarithmic gap makes every later vertical derivative a small fraction of the
leading reference scale times leading angular speed. -/
theorem later_verticalScaleDerivative_le (G : AngularGeometry P) {sign : Bool} {j l : Fin m}
    (hjl : j < l) {z : ℂ} (hz : z ∈ (G.room sign j).domain) {gap : ℝ}
    (he : G.error.value z.re ≤ 1 / 10)
    (hgap : P.referenceLog l z.re ≤ P.referenceLog j z.re - gap) :
    |verticalScaleDerivative G sign j l z| ≤
      (36 / 25 * Real.exp (-gap)) * Real.exp (P.referenceLog j z.re) * P.rate j z.re := by
  have hstart : (G.room sign l).start < z.re := by
    rw [G.common_start sign l, ← G.common_start sign j]
    exact hz.1
  have hΛ : 0 ≤ P.rate l z.re := (G.rates_positive sign l z.re hstart).le
  have hΛorder := (G.real_rate_order sign j j l z.re hz.1 hjl).le
  have he0 := G.error.nonnegative z.re
  have hE : Real.exp (P.referenceLog l z.re + G.error.value z.re) ≤
      Real.exp (P.referenceLog j z.re - gap) * (6 / 5) := by
    rw [Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr hgap) (exp_le_six_fifths he)
      (Real.exp_pos _).le (Real.exp_pos _).le
  have hspeed : (1 + 2 * G.error.value z.re) * P.rate l z.re ≤ 6 / 5 * P.rate j z.re := by
    calc
      _ ≤ 6 / 5 * P.rate l z.re := mul_le_mul_of_nonneg_right (by linarith) hΛ
      _ ≤ _ := mul_le_mul_of_nonneg_left hΛorder (by norm_num)
  calc
    _ ≤ _ := abs_verticalScaleDerivative_le G hjl.le hz
    _ ≤ (Real.exp (P.referenceLog j z.re - gap) * (6 / 5)) * (6 / 5 * P.rate j z.re) :=
      mul_le_mul hE hspeed (mul_nonneg (by linarith) hΛ) (by positivity)
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

end Hilbert16.MixedLayers.ChargeLeadTransition
