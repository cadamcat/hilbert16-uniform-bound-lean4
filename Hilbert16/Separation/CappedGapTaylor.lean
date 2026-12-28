import Hilbert16.Separation.CappedGap
import Hilbert16.Separation.CappedGapAlgebra
/-!
Quadratic input Taylor errors propagate through a positive capped gap
with the same weighted speed as its exact derivative. A small relative
height gives the denominator control internally, while the child rate
appears only once beyond that weighted speed.
Source: §2, lines 426–447; §3, lines 959–977.
-/

namespace Hilbert16.Separation

/-- A quadratic error at a small imaginary displacement controls both the
linear size and the absolute size of the relative input perturbation. -/
theorem norm_perturbation_le_of_quadratic_error {w : ℂ} {t K : ℝ}
    (hK : 0 ≤ K) (hsmall : |t| ≤ 1 / (4 * (K + 1)))
    (herr : ‖w - Complex.I * (t : ℂ)‖ ≤ K * t ^ 2) :
    ‖w‖ ≤ 2 * |t| ∧ ‖w‖ ≤ 1 / 2 := by
  have hprod := (le_div_iff₀ (by positivity : 0 < 4 * (K + 1))).mp hsmall
  have hquarter : |t| ≤ 1 / 4 := by
    nlinarith only [hprod, mul_nonneg hK (abs_nonneg t)]
  have hKsmall : K * |t| ≤ 1 := by
    nlinarith only [hprod, abs_nonneg t]
  have hpaid : K * t ^ 2 ≤ |t| := by
    calc
      _ = (K * |t|) * |t| := by rw [← sq_abs]; ring
      _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right hKsmall (abs_nonneg t)
      _ = _ := one_mul _
  have htriangle := norm_add_le (w - Complex.I * (t : ℂ)) (Complex.I * (t : ℂ))
  simp only [sub_add_cancel, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, one_mul] at htriangle
  constructor <;> linarith only [htriangle, herr, hpaid, hquarter]

/-- The complex capped gap has a quadratic linear-model remainder paid
by its exact weighted derivative speed times the child's rate. Relative
size and denominator guards follow from the one height condition. -/
theorem norm_cappedGap_linear_remainder_le {x y K L v : ℝ} {a b : ℂ}
    (hx : 0 < x) (hy : 0 < y) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hsmall : |v| * L ≤ 1 / (4 * (K + 1)))
    (ha : ‖a - Complex.I * (v : ℂ)‖ ≤ v ^ 2)
    (hb : ‖b - Complex.I * (v : ℂ) * (L : ℂ)‖ ≤ K * v ^ 2 * L ^ 2) :
    let g := cappedGap x y
    let θ := x / (x + y)
    ‖cappedGap ((x : ℂ) * (1 + a)) ((y : ℂ) * (1 + b)) - (g : ℂ) -
      Complex.I * (v : ℂ) * ((g * (1 - θ) + g * θ * L : ℝ) : ℂ)‖ ≤
      (K + 32) * v ^ 2 * (g * (1 - θ) + g * θ * L) * L := by
  let g : ℝ := cappedGap x y
  let θ : ℝ := x / (x + y)
  let A : ℝ := g * (1 - θ)
  let S : ℝ := g * θ
  let B : ℝ := S * L
  let D : ℝ := A + B
  let q : ℂ := cappedGap ((x : ℂ) * (1 + a)) ((y : ℂ) * (1 + b)) - (g : ℂ) -
    (g : ℂ) * ((1 - (θ : ℂ)) * a + (θ : ℂ) * b)
  change ‖cappedGap ((x : ℂ) * (1 + a)) ((y : ℂ) * (1 + b)) - (g : ℂ) -
    Complex.I * (v : ℂ) * (D : ℂ)‖ ≤ (K + 32) * v ^ 2 * D * L
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hg : 0 ≤ g := (cappedGap_pos hx hy).le
  have hθ : 0 ≤ θ := (div_pos hx (add_pos hx hy)).le
  have hθone : θ ≤ 1 := (div_le_one (add_pos hx hy)).mpr (by linarith only [hy])
  have hθleft : 0 ≤ 1 - θ := sub_nonneg.mpr hθone
  have hA : 0 ≤ A := mul_nonneg hg hθleft
  have hS : 0 ≤ S := mul_nonneg hg hθ
  have hB : 0 ≤ B := mul_nonneg hS hL0
  have hvL : |v| ≤ |v| * L := by
    nlinarith only [mul_nonneg (abs_nonneg v) (sub_nonneg.mpr hL)]
  have haK : ‖a - Complex.I * (v : ℂ)‖ ≤ K * v ^ 2 :=
    ha.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hK) (sq_nonneg v)])
  obtain ⟨hna, hnaHalf⟩ := norm_perturbation_le_of_quadratic_error hK0 (hvL.trans hsmall) haK
  have hbModel : ‖b - Complex.I * ((v * L : ℝ) : ℂ)‖ ≤ K * (v * L) ^ 2 := by
    simpa only [Complex.ofReal_mul, mul_assoc, mul_pow] using hb
  have hbSmall : |v * L| ≤ 1 / (4 * (K + 1)) := by
    simpa only [abs_mul, abs_of_nonneg hL0] using hsmall
  obtain ⟨hnbRaw, hnbHalf⟩ := norm_perturbation_le_of_quadratic_error hK0 hbSmall hbModel
  have hnb : ‖b‖ ≤ 2 * |v| * L := by
    simpa only [abs_mul, abs_of_nonneg hL0, mul_assoc] using hnbRaw
  have hdiff : ‖a - b‖ ≤ 4 * |v| * L := by
    have h := norm_sub_le a b
    linarith only [h, hna, hnb, hvL]
  have hsquare : ‖a - b‖ ^ 2 ≤ 16 * v ^ 2 * L ^ 2 := by
    calc
      _ ≤ (4 * |v| * L) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
      _ = _ := by simp only [mul_pow, sq_abs]; ring
  have hquadRaw := norm_cappedGap_input_remainder_le hx hy
    (by norm_num : (1 / 2 : ℝ) < 1) hnaHalf hnbHalf
  change ‖q‖ ≤ g * (θ * (1 - θ) / (1 - 1 / 2)) * ‖a - b‖ ^ 2 at hquadRaw
  have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  have hinv : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
  have hquadBase : ‖q‖ ≤ 2 * g * θ * (1 - θ) * ‖a - b‖ ^ 2 :=
    hquadRaw.trans_eq (by rw [hhalf, div_eq_mul_inv, hinv]; ring)
  have hquad : ‖q‖ ≤ 32 * v ^ 2 * D * L := by
    calc
      _ ≤ 2 * g * θ * (1 - θ) * ‖a - b‖ ^ 2 := hquadBase
      _ ≤ 2 * g * θ * (1 - θ) * (16 * v ^ 2 * L ^ 2) :=
        mul_le_mul_of_nonneg_left hsquare (by positivity)
      _ ≤ (2 * g * θ) * 1 * (16 * v ^ 2 * L ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hθ] : 1 - θ ≤ 1) (by positivity))
          (by positivity)
      _ = 32 * v ^ 2 * B * L := by dsimp only [B, S]; ring
      _ ≤ 32 * v ^ 2 * D * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (show B ≤ D by dsimp only [D]; linarith only [hA]) (by positivity)) hL0
  have hlinA : ‖(A : ℂ) * (a - Complex.I * (v : ℂ))‖ ≤ A * v ^ 2 := by
    rw [norm_mul, Complex.norm_of_nonneg hA]
    exact mul_le_mul_of_nonneg_left ha hA
  have hlinB : ‖(S : ℂ) * (b - Complex.I * (v : ℂ) * (L : ℂ))‖ ≤ S * (K * v ^ 2 * L ^ 2) := by
    rw [norm_mul, Complex.norm_of_nonneg hS]
    exact mul_le_mul_of_nonneg_left hb hS
  have hKL : 1 ≤ K * L := by
    simpa only [one_mul] using mul_le_mul hK hL (by norm_num : (0 : ℝ) ≤ 1) hK0
  have hpay : A * v ^ 2 ≤ (K * L) * (A * v ^ 2) := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hKL (mul_nonneg hA (sq_nonneg v))
  have hlinear : A * v ^ 2 + S * (K * v ^ 2 * L ^ 2) ≤ K * v ^ 2 * D * L := by
    calc
      _ ≤ (K * L) * (A * v ^ 2) + S * (K * v ^ 2 * L ^ 2) := add_le_add hpay le_rfl
      _ = _ := by dsimp only [D, B]; ring
  have heq : cappedGap ((x : ℂ) * (1 + a)) ((y : ℂ) * (1 + b)) - (g : ℂ) -
      Complex.I * (v : ℂ) * (D : ℂ) =
      q + (A : ℂ) * (a - Complex.I * (v : ℂ)) +
        (S : ℂ) * (b - Complex.I * (v : ℂ) * (L : ℂ)) := by
    dsimp only [q, D, B, A, S]
    push_cast
    ring
  rw [heq]
  calc
    _ ≤ ‖q + (A : ℂ) * (a - Complex.I * (v : ℂ))‖ +
        ‖(S : ℂ) * (b - Complex.I * (v : ℂ) * (L : ℂ))‖ := norm_add_le _ _
    _ ≤ (‖q‖ + ‖(A : ℂ) * (a - Complex.I * (v : ℂ))‖) +
        ‖(S : ℂ) * (b - Complex.I * (v : ℂ) * (L : ℂ))‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (32 * v ^ 2 * D * L + A * v ^ 2) + S * (K * v ^ 2 * L ^ 2) :=
      add_le_add (add_le_add hquad hlinA) hlinB
    _ = 32 * v ^ 2 * D * L + (A * v ^ 2 + S * (K * v ^ 2 * L ^ 2)) := by ring
    _ ≤ 32 * v ^ 2 * D * L + K * v ^ 2 * D * L := add_le_add le_rfl hlinear
    _ = _ := by ring

end Hilbert16.Separation

#print axioms Hilbert16.Separation.norm_perturbation_le_of_quadratic_error
#print axioms Hilbert16.Separation.norm_cappedGap_linear_remainder_le
