import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Hilbert16.Blueprint.FlagGeometry
/-!
# Later real parts near the real ray
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/- Proof sketch. Let `u := z.re`, `e := G.error.value u`, `ℓ_x := (G.determination sign j).logarithm x z`. `Λ_x ≤ Λ_j` for `x ≥ j` (`real_rate_order`, or equality; `hz.1` gives the start). By `angular_imaginary` (`j ≤ x`), `|Im ℓ_x| ≤ |z.im| Λ_x (1 + e) ≤ 11/10` for `x = i, l`. `Real.one_sub_sq_div_two_le_cos` gives `cos (Im ℓ_i) ≥ 1 - (11/10)^2/2 ≥ 1/3`. `Re Z_x = exp (Re ℓ_x) cos (Im ℓ_x)` (`Complex.exp_re`; `scale = exp logarithm`), `|Re ℓ_x - L_x| ≤ e` (`angular_real`). So `Re Z_i ≥ exp (L_i - e) / 3 > 0` and `Re Z_l ≤ exp (L_l + e) ≤ 3 exp (2e) exp (L_l - L_i) Re Z_i ≤ 4 exp (-(L_i - L_l)) Re Z_i` (`exp (1/5) ≤ 4/3`). -/

/-- The exponential of twice a number in `[0, 1/10]` is at most `4/3`. -/
private lemma exp_two_mul_le_four_thirds {e : ℝ} (h1 : e ≤ 1 / 10) :
    Real.exp (2 * e) ≤ 4 / 3 := by
  have hX : 0 < Real.exp (2 * e) := Real.exp_pos _
  have hY : 1 - 2 * e ≤ Real.exp (-(2 * e)) := by
    have := Real.add_one_le_exp (-(2 * e))
    linarith
  have hprod : Real.exp (2 * e) * Real.exp (-(2 * e)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hkey := mul_le_mul_of_nonneg_left hY hX.le
  rw [hprod] at hkey
  have h45 : (4 / 5 : ℝ) ≤ 1 - 2 * e := by linarith
  have h46 := mul_le_mul_of_nonneg_left h45 hX.le
  linarith

/-- Within angular height `1/Λ_j` of the real ray, every retained cosine is bounded below, so later real parts carry the exponential real gap. -/
theorem nearRay_later_ratio (G : AngularGeometry P) {sign : Bool} {j i l : Fin m}
    (hji : j ≤ i) (hil : i < l) {z : ℂ} (hz : z ∈ (G.room sign j).domain)
    (hv : |z.im| * P.rate j z.re ≤ 1) (he : G.error.value z.re ≤ 1 / 10) :
    0 < ((G.determination sign j).scale i z).re ∧
      ((G.determination sign j).scale l z).re ≤
        4 * Real.exp (-(P.referenceLog i z.re - P.referenceLog l z.re)) *
          ((G.determination sign j).scale i z).re := by
  have hz0 : (G.room sign j).start < z.re := hz.1
  have hs : ∀ x : Fin m, (G.room sign x).start < z.re := by
    intro x
    have h1 := G.common_start sign x
    have h2 := G.common_start sign j
    linarith
  -- Rates decrease along the index order and stay positive.
  have hrate : P.rate i z.re ≤ P.rate j z.re := by
    rcases eq_or_lt_of_le hji with h | h
    · exact le_of_eq (by rw [h])
    · exact le_of_lt (G.real_rate_order sign j j i z.re (hs j) h)
  have hΛpos : 0 < P.rate i z.re := G.rates_positive sign i z.re (hs i)
  have he0 : 0 ≤ G.error.value z.re := G.error.nonnegative z.re
  -- The weighted height `|Im z| Λ_i` is at most one.
  have hw : |z.im| * P.rate i z.re ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hrate (abs_nonneg _)) hv
  have hw0 : 0 ≤ |z.im| * P.rate i z.re := mul_nonneg (abs_nonneg _) hΛpos.le
  have hew : G.error.value z.re * (|z.im| * P.rate i z.re) ≤ 1 / 10 := by
    have := mul_le_mul he hw hw0 (by norm_num)
    linarith
  -- The imaginary part of the logarithm stays within 11/10 of zero.
  have hA_im_err :
      |((G.determination sign j).logarithm i z).im - z.im * P.rate i z.re| ≤
        G.error.value z.re * (|z.im| * P.rate i z.re) :=
    (G.angular_imaginary sign j i z hji hz).trans_eq (by ring)
  have hvΛ : |z.im * P.rate i z.re| ≤ 1 := by
    rw [abs_mul, abs_of_pos hΛpos]
    exact hw
  have hA_im : |((G.determination sign j).logarithm i z).im| ≤ 11 / 10 := by
    have h1 := abs_le.mp hvΛ
    have h2 := abs_le.mp hA_im_err
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hew]
  -- Hence the cosine of the imaginary part is at least 1/3.
  have hcos : 1 / 3 ≤ Real.cos ((G.determination sign j).logarithm i z).im := by
    have hc := Real.one_sub_sq_div_two_le_cos
      (x := ((G.determination sign j).logarithm i z).im)
    have hsq : ((G.determination sign j).logarithm i z).im ^ 2 ≤ 121 / 100 := by
      nlinarith [sq_abs ((G.determination sign j).logarithm i z).im,
        abs_nonneg ((G.determination sign j).logarithm i z).im, hA_im]
    linarith
  -- Real parts of the two scales.
  have hZi : ((G.determination sign j).scale i z).re =
      Real.exp ((G.determination sign j).logarithm i z).re *
        Real.cos ((G.determination sign j).logarithm i z).im := by
    unfold BandDetermination.scale
    rw [Complex.exp_re]
  have hZl : ((G.determination sign j).scale l z).re =
      Real.exp ((G.determination sign j).logarithm l z).re *
        Real.cos ((G.determination sign j).logarithm l z).im := by
    unfold BandDetermination.scale
    rw [Complex.exp_re]
  -- Real logarithms stay within the error of the reference logarithms.
  have hA_re : |((G.determination sign j).logarithm i z).re -
      P.referenceLog i z.re| ≤ G.error.value z.re :=
    G.angular_real sign j i z hji hz
  have hB_re : |((G.determination sign j).logarithm l z).re -
      P.referenceLog l z.re| ≤ G.error.value z.re :=
    G.angular_real sign j l z (le_trans hji hil.le) hz
  have hA_lo := (abs_le.mp hA_re).1
  have hB_hi := (abs_le.mp hB_re).2
  have hpos : 0 < ((G.determination sign j).scale i z).re := by
    rw [hZi]
    exact mul_pos (Real.exp_pos _) (by linarith)
  refine ⟨hpos, ?_⟩
  have hl_upper : ((G.determination sign j).scale l z).re ≤
      Real.exp (P.referenceLog l z.re + G.error.value z.re) := by
    rw [hZl]
    calc Real.exp ((G.determination sign j).logarithm l z).re *
          Real.cos ((G.determination sign j).logarithm l z).im
        ≤ Real.exp ((G.determination sign j).logarithm l z).re :=
          mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)
      _ ≤ Real.exp (P.referenceLog l z.re + G.error.value z.re) :=
          Real.exp_le_exp.mpr (by linarith)
  have hi_lower : Real.exp (P.referenceLog i z.re - G.error.value z.re) / 3 ≤
      ((G.determination sign j).scale i z).re := by
    rw [hZi]
    have h1 : Real.exp (P.referenceLog i z.re - G.error.value z.re) ≤
        Real.exp ((G.determination sign j).logarithm i z).re :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 := mul_le_mul_of_nonneg_left hcos
      (Real.exp_pos ((G.determination sign j).logarithm i z).re).le
    linarith
  -- Splitting the exponentials of the final bound.
  have hfin_eq : 4 * Real.exp (-(P.referenceLog i z.re - P.referenceLog l z.re)) *
      (Real.exp (P.referenceLog i z.re - G.error.value z.re) / 3) =
      4 / 3 * Real.exp (P.referenceLog l z.re - G.error.value z.re) := by
    have hprod : Real.exp (-(P.referenceLog i z.re - P.referenceLog l z.re)) *
        Real.exp (P.referenceLog i z.re - G.error.value z.re) =
        Real.exp (P.referenceLog l z.re - G.error.value z.re) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hring : 4 * Real.exp (-(P.referenceLog i z.re - P.referenceLog l z.re)) *
        (Real.exp (P.referenceLog i z.re - G.error.value z.re) / 3) =
        4 / 3 * (Real.exp (-(P.referenceLog i z.re - P.referenceLog l z.re)) *
          Real.exp (P.referenceLog i z.re - G.error.value z.re)) := by
      ring
    rw [hring, hprod]
  have hexp_split : Real.exp (P.referenceLog l z.re + G.error.value z.re) =
      Real.exp (2 * G.error.value z.re) *
        Real.exp (P.referenceLog l z.re - G.error.value z.re) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp_bd : Real.exp (2 * G.error.value z.re) *
      Real.exp (P.referenceLog l z.re - G.error.value z.re) ≤
      4 / 3 * Real.exp (P.referenceLog l z.re - G.error.value z.re) :=
    mul_le_mul_of_nonneg_right (exp_two_mul_le_four_thirds he) (Real.exp_pos _).le
  have hmono : 4 * Real.exp (-(P.referenceLog i z.re - P.referenceLog l z.re)) *
      (Real.exp (P.referenceLog i z.re - G.error.value z.re) / 3) ≤
      4 * Real.exp (-(P.referenceLog i z.re - P.referenceLog l z.re)) *
        ((G.determination sign j).scale i z).re :=
    mul_le_mul_of_nonneg_left hi_lower (by positivity)
  linarith [hl_upper, hexp_split, hexp_bd, hfin_eq, hmono]

end Hilbert16.OneRateLayers
