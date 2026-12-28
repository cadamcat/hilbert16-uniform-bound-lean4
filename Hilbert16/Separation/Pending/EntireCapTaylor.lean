import Hilbert16.Separation.CappedGapTaylor
import Hilbert16.Separation.EntireCapDefs
import Hilbert16.Separation.Pending.EntireCapRemainderBound
import Hilbert16.Separation.Pending.EntireCapRemainderIdentity
/-!
The entire cap on a tube: perturbing its real inputs by `x a` and `y b`, with
`a ≈ i v` and `b ≈ i v L` to second order, changes it by `i v D` up to a
quadratic error `(K + 32) v^2 D L`, where `D = A + S L` is its rate,
`A = x e^{-r}`, `S = y (1 - (1 + r) e^{-r})`, `r = x / y`.
Source: 02-flags.tex:305–320, 426–447; 03-separation.tex:959–977.
-/

namespace Hilbert16.Separation

/- Proof sketch.
(1) `‖a‖ ≤ 2 |v|` and `‖b‖ ≤ 2 |v| L` by `norm_perturbation_le_of_quadratic_error`
    (CappedGapTaylor.lean:15; for `a` with `K := 1`, `t := v`, using
    `|v| ≤ |v| L ≤ 1/64`; for `b` with `t := v * L`); hence `‖a‖, ‖b‖ ≤ 1/32`,
    `‖1 + b‖ ≥ 31/32`, and `‖a - b‖ ≤ 4 |v| L`.
(2) With `A, S, g` as in `entireCappedGap_perturbed_remainder`:
    `G - g - i v D = A (a - i v) + S (b - i v L) + Rem` where `Rem` is the right side of
    that identity (`ring` after rewriting by the identity; `D = A + S L`).
(3) `‖Rem‖ ≤ 2 S ‖a - b‖^2 ≤ 32 S v^2 L^2` (`norm_entireCap_remainder_le`).
(4) `0 ≤ A`, `0 ≤ S` (`1 + r ≤ exp r`, `Real.add_one_le_exp`), so
    `‖G - g - i v D‖ ≤ A v^2 + K S v^2 L^2 + 32 S v^2 L^2 ≤ (K + 32) v^2 L (A + S L)`
    using `1 ≤ L` and `1 ≤ K + 32` (`nlinarith`). -/
/-- The entire cap's tube Taylor bound with the homogeneous input weights.
Source: 02-flags.tex:305–320, 426–447; 03-separation.tex:959–977. -/
theorem norm_entireCappedGap_linear_remainder_le {x y K L v : ℝ} {a b : ℂ}
    (hx : 0 < x) (hy : 0 < y) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hsmall : |v| * L ≤ 1 / (32 * (K + 1)))
    (ha : ‖a - Complex.I * (v : ℂ)‖ ≤ v ^ 2)
    (hb : ‖b - Complex.I * (v : ℂ) * (L : ℂ)‖ ≤ K * v ^ 2 * L ^ 2) :
    let r : ℝ := x / y
    let g : ℝ := y * (1 - Real.exp (-r))
    let D : ℝ := x * Real.exp (-r) + y * (1 - (1 + r) * Real.exp (-r)) * L
    ‖entireCappedGap ((x : ℂ) * (1 + a)) ((y : ℂ) * (1 + b)) - (g : ℂ) -
      Complex.I * (v : ℂ) * (D : ℂ)‖ ≤ (K + 32) * v ^ 2 * D * L := by
  let r : ℝ := x / y
  let g : ℝ := y * (1 - Real.exp (-r))
  let A : ℝ := x * Real.exp (-r)
  let S : ℝ := y * (1 - (1 + r) * Real.exp (-r))
  let D : ℝ := A + S * L
  let q : ℂ := entireCappedGap ((x : ℂ) * (1 + a)) ((y : ℂ) * (1 + b)) -
    ((g : ℂ) + (A : ℂ) * a + (S : ℂ) * b)
  change ‖entireCappedGap ((x : ℂ) * (1 + a)) ((y : ℂ) * (1 + b)) - (g : ℂ) -
    Complex.I * (v : ℂ) * (D : ℂ)‖ ≤ (K + 32) * v ^ 2 * D * L
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hA : 0 ≤ A := mul_nonneg hx.le (Real.exp_pos _).le
  have hS : 0 ≤ S := by
    have hex : Real.exp r * Real.exp (-r) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp r) (Real.exp_pos (-r)).le
    have : 0 ≤ 1 - (1 + r) * Real.exp (-r) := by nlinarith only [h, hex]
    exact mul_nonneg hy.le this
  have hvL : |v| ≤ |v| * L := by
    nlinarith only [mul_nonneg (abs_nonneg v) (sub_nonneg.mpr hL)]
  have hsmall64 : |v| * L ≤ 1 / 64 := hsmall.trans
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 64) (by linarith only [hK]))
  have hsmall4 : |v| * L ≤ 1 / (4 * (K + 1)) := hsmall.trans
    (one_div_le_one_div_of_le (by positivity) (by linarith only [hK]))
  have haK : ‖a - Complex.I * (v : ℂ)‖ ≤ K * v ^ 2 :=
    ha.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hK) (sq_nonneg v)])
  obtain ⟨hna, _⟩ := norm_perturbation_le_of_quadratic_error hK0 (hvL.trans hsmall4) haK
  have hbModel : ‖b - Complex.I * ((v * L : ℝ) : ℂ)‖ ≤ K * (v * L) ^ 2 := by
    simpa only [Complex.ofReal_mul, mul_assoc, mul_pow] using hb
  have hbSmall : |v * L| ≤ 1 / (4 * (K + 1)) := by
    simpa only [abs_mul, abs_of_nonneg hL0] using hsmall4
  obtain ⟨hnbRaw, _⟩ := norm_perturbation_le_of_quadratic_error hK0 hbSmall hbModel
  have hnb : ‖b‖ ≤ 2 * |v| * L := by
    simpa only [abs_mul, abs_of_nonneg hL0, mul_assoc] using hnbRaw
  have hna32 : ‖a‖ ≤ 1 / 32 := by linarith only [hna, hvL, hsmall64]
  have hnb32 : ‖b‖ ≤ 1 / 32 := by linarith only [hnb, hsmall64]
  have hbne : 1 + b ≠ 0 := by
    intro h
    have hbval : b = -1 := by linear_combination h
    rw [hbval, norm_neg, norm_one] at hnb32
    norm_num at hnb32
  have hdiff : ‖a - b‖ ≤ 4 * |v| * L := by
    have h := norm_sub_le a b
    linarith only [h, hna, hnb, hvL]
  have hsquare : ‖a - b‖ ^ 2 ≤ 16 * v ^ 2 * L ^ 2 := by
    calc
      _ ≤ (4 * |v| * L) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
      _ = _ := by simp only [mul_pow, sq_abs]; ring
  have hquadBase : ‖q‖ ≤ 2 * S * ‖a - b‖ ^ 2 := by
    dsimp only [q, g, A, S, r]
    rw [entireCappedGap_perturbed_remainder hy hbne, norm_neg]
    exact norm_entireCap_remainder_le hx hy hna32 hnb32
  have hquad : ‖q‖ ≤ 32 * v ^ 2 * D * L := by
    calc
      _ ≤ 2 * S * ‖a - b‖ ^ 2 := hquadBase
      _ ≤ 2 * S * (16 * v ^ 2 * L ^ 2) :=
        mul_le_mul_of_nonneg_left hsquare (by positivity)
      _ = 32 * v ^ 2 * (S * L) * L := by ring
      _ ≤ 32 * v ^ 2 * D * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (show S * L ≤ D by dsimp only [D]; linarith only [hA]) (by positivity)) hL0
  have hlinA : ‖(A : ℂ) * (a - Complex.I * (v : ℂ))‖ ≤ A * v ^ 2 := by
    rw [norm_mul, Complex.norm_of_nonneg hA]
    exact mul_le_mul_of_nonneg_left ha hA
  have hlinS : ‖(S : ℂ) * (b - Complex.I * (v : ℂ) * (L : ℂ))‖ ≤
      S * (K * v ^ 2 * L ^ 2) := by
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
      _ = _ := by dsimp only [D]; ring
  have heq : entireCappedGap ((x : ℂ) * (1 + a)) ((y : ℂ) * (1 + b)) - (g : ℂ) -
      Complex.I * (v : ℂ) * (D : ℂ) =
      q + (A : ℂ) * (a - Complex.I * (v : ℂ)) +
        (S : ℂ) * (b - Complex.I * (v : ℂ) * (L : ℂ)) := by
    dsimp only [q, D]
    push_cast
    ring
  rw [heq]
  calc
    _ ≤ ‖q + (A : ℂ) * (a - Complex.I * (v : ℂ))‖ +
        ‖(S : ℂ) * (b - Complex.I * (v : ℂ) * (L : ℂ))‖ := norm_add_le _ _
    _ ≤ (‖q‖ + ‖(A : ℂ) * (a - Complex.I * (v : ℂ))‖) +
        ‖(S : ℂ) * (b - Complex.I * (v : ℂ) * (L : ℂ))‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (32 * v ^ 2 * D * L + A * v ^ 2) + S * (K * v ^ 2 * L ^ 2) :=
      add_le_add (add_le_add hquad hlinA) hlinS
    _ = 32 * v ^ 2 * D * L + (A * v ^ 2 + S * (K * v ^ 2 * L ^ 2)) := by ring
    _ ≤ 32 * v ^ 2 * D * L + K * v ^ 2 * D * L := add_le_add le_rfl hlinear
    _ = _ := by ring

end Hilbert16.Separation
