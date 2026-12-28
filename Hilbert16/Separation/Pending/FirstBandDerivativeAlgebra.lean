import Hilbert16.Blueprint.FlagGeometry
/-!
A barrier derivative whose leading term points in the lateral direction and
dominates its bias and later-term corrections has a signed imaginary part
bounded below, and is at most twice its leading size.
Source: 03-separation.tex:413–433.
-/

open Set Filter Hilbert16.Blueprint

namespace Hilbert16.Separation

/- Proof sketch. Put `X := (Z * D - bias') * Φ - W * S` and `s := lateralSign sign`
(`s = 1` or `s = -1`, `|s| = 1`). From `‖D - Λ‖ ≤ Λ/8` and `‖Φ - 1‖ ≤ 1/8`:
`‖D * Φ - Λ‖ ≤ ‖D - Λ‖ * ‖Φ‖ + Λ * ‖Φ - 1‖ ≤ 17 Λ / 64`. Hence
`s * (Z * D * Φ).im ≥ Λ * s * Z.im - ‖Z‖ * 17 Λ / 64 ≥ 15 Λ ‖Z‖ / 64`,
`|s * (bias' * Φ).im| ≤ 2 * 9/8 = 9/4`, `|s * (W * S).im| ≤ W ‖S‖ ≤ Λ ‖Z‖ / 24`.
So `s * X.im ≥ 37 Λ ‖Z‖ / 192 - 9/4 > 0` by `64 ≤ Λ ‖Z‖`. For the norm,
`‖X‖ ≤ ‖Z‖ * 81 Λ / 64 + 9/4 + Λ ‖Z‖ / 24 ≤ 2 Λ ‖Z‖`. -/
/-- Signed transversality and size of a dominated barrier derivative.
Source: 03-separation.tex:413–433. -/
theorem signed_im_dominated_barrier_derivative (sign : Bool) {Z D Φ bias' S : ℂ} {Λ W : ℝ}
    (hΛ : 0 ≤ Λ) (hZ : ‖Z‖ / 2 ≤ lateralSign sign * Z.im)
    (hD : ‖D - (Λ : ℂ)‖ ≤ Λ / 8) (hΦ : ‖Φ - 1‖ ≤ 1 / 8) (hbias : ‖bias'‖ ≤ 2)
    (hW : 0 ≤ W) (hS : W * ‖S‖ ≤ Λ * ‖Z‖ / 24) (hlarge : 64 ≤ Λ * ‖Z‖) :
    0 < lateralSign sign * ((Z * D - bias') * Φ - (W : ℂ) * S).im ∧
      ‖(Z * D - bias') * Φ - (W : ℂ) * S‖ ≤ 2 * Λ * ‖Z‖ := by
  let s := lateralSign sign
  have hsabs : |s| = 1 := by
    cases sign <;> simp [s, lateralSign]
  have hΦnorm : ‖Φ‖ ≤ (9 : ℝ) / 8 := by
    calc
      ‖Φ‖ = ‖(Φ - 1) + (1 : ℂ)‖ := by congr 1 <;> ring
      _ ≤ ‖Φ - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ (1 : ℝ) / 8 + 1 := by
        norm_num at hΦ ⊢
        linarith
      _ = 9 / 8 := by norm_num
  have hcloseEq : D * Φ - (Λ : ℂ) =
      (D - (Λ : ℂ)) * Φ + (Λ : ℂ) * (Φ - 1) := by ring
  have hclose : ‖D * Φ - (Λ : ℂ)‖ ≤ 17 * Λ / 64 := by
    rw [hcloseEq]
    calc
      ‖(D - (Λ : ℂ)) * Φ + (Λ : ℂ) * (Φ - 1)‖ ≤
          ‖D - (Λ : ℂ)‖ * ‖Φ‖ + ‖(Λ : ℂ)‖ * ‖Φ - 1‖ := by
        simpa only [norm_mul] using norm_add_le
          ((D - (Λ : ℂ)) * Φ) ((Λ : ℂ) * (Φ - 1))
      _ ≤ (Λ / 8) * (9 / 8) + Λ * (1 / 8) := by
        have hfirst := mul_le_mul hD hΦnorm (norm_nonneg Φ)
          (div_nonneg hΛ (by norm_num : (0 : ℝ) ≤ 8))
        have hsecond : ‖(Λ : ℂ)‖ * ‖Φ - 1‖ ≤ Λ * (1 / 8) := by
          rw [Complex.norm_of_nonneg hΛ]
          exact mul_le_mul_of_nonneg_left hΦ hΛ
        exact add_le_add hfirst hsecond
      _ = 17 * Λ / 64 := by ring
  let E : ℂ := D * Φ - (Λ : ℂ)
  have hEnorm : ‖E‖ ≤ 17 * Λ / 64 := by simpa [E] using hclose
  have herrorSigned : |s * (Z * E).im| ≤ ‖Z‖ * (17 * Λ / 64) := by
    rw [abs_mul, hsabs, one_mul]
    calc
      |(Z * E).im| ≤ ‖Z * E‖ := Complex.abs_im_le_norm _
      _ = ‖Z‖ * ‖E‖ := norm_mul _ _
      _ ≤ ‖Z‖ * (17 * Λ / 64) :=
        mul_le_mul_of_nonneg_left hEnorm (norm_nonneg Z)
  have hmainEq : Z * D * Φ = (Λ : ℂ) * Z + Z * E := by
    dsimp [E]
    ring
  have hmainIm : (Z * D * Φ).im = ((Λ : ℂ) * Z).im + (Z * E).im := by
    rw [hmainEq, Complex.add_im]
  have hscalarIm : ((Λ : ℂ) * Z).im = Λ * Z.im := by
    simp [Complex.mul_im]
  have hlead : Λ * ‖Z‖ / 2 ≤ s * (Λ * Z.im) := by
    have h := mul_le_mul_of_nonneg_left hZ hΛ
    nlinarith
  have hmainLower : Λ * ‖Z‖ / 2 - ‖Z‖ * (17 * Λ / 64) ≤
      s * (Z * D * Φ).im := by
    rw [hmainIm, hscalarIm]
    have herr := (abs_le.mp herrorSigned).1
    nlinarith [hlead]
  have hbiasNorm : ‖bias' * Φ‖ ≤ (9 : ℝ) / 4 := by
    calc
      ‖bias' * Φ‖ = ‖bias'‖ * ‖Φ‖ := norm_mul _ _
      _ ≤ 2 * (9 / 8) :=
        mul_le_mul hbias hΦnorm (norm_nonneg Φ) (by norm_num)
      _ = 9 / 4 := by norm_num
  have hbiasSigned : |s * (bias' * Φ).im| ≤ 9 / 4 := by
    rw [abs_mul, hsabs, one_mul]
    exact (Complex.abs_im_le_norm _).trans hbiasNorm
  have hWnorm : ‖(W : ℂ) * S‖ ≤ Λ * ‖Z‖ / 24 := by
    calc
      ‖(W : ℂ) * S‖ = W * ‖S‖ := by
        rw [norm_mul, Complex.norm_of_nonneg hW]
      _ ≤ Λ * ‖Z‖ / 24 := hS
  have hWSigned : |s * ((W : ℂ) * S).im| ≤ Λ * ‖Z‖ / 24 := by
    rw [abs_mul, hsabs, one_mul]
    exact (Complex.abs_im_le_norm _).trans hWnorm
  have hCeq : (Z * D - bias') * Φ - (W : ℂ) * S =
      Z * D * Φ - bias' * Φ - (W : ℂ) * S := by ring
  have hCim : ((Z * D - bias') * Φ - (W : ℂ) * S).im =
      (Z * D * Φ).im - (bias' * Φ).im - ((W : ℂ) * S).im := by
    rw [hCeq, Complex.sub_im, Complex.sub_im]
  have hfinalLower : 37 * Λ * ‖Z‖ / 192 - 9 / 4 ≤
      s * ((Z * D - bias') * Φ - (W : ℂ) * S).im := by
    rw [hCim]
    have hbiasHi := (abs_le.mp hbiasSigned).2
    have hWHi := (abs_le.mp hWSigned).2
    have hsplit : s * ((Z * D * Φ).im - (bias' * Φ).im - ((W : ℂ) * S).im) =
        s * (Z * D * Φ).im - s * (bias' * Φ).im - s * ((W : ℂ) * S).im := by ring
    rw [hsplit]
    calc
      37 * Λ * ‖Z‖ / 192 - 9 / 4 ≤
          (Λ * ‖Z‖ / 2 - ‖Z‖ * (17 * Λ / 64)) - 9 / 4 - Λ * ‖Z‖ / 24 := by
        nlinarith
      _ ≤ s * (Z * D * Φ).im - 9 / 4 - Λ * ‖Z‖ / 24 := by
        linarith [hmainLower]
      _ ≤ s * (Z * D * Φ).im - s * (bias' * Φ).im - s * ((W : ℂ) * S).im := by
        linarith [hbiasHi, hWHi]
  have hpositive : 0 < 37 * Λ * ‖Z‖ / 192 - 9 / 4 := by
    nlinarith [hlarge]
  have hDPhiNorm : ‖D * Φ‖ ≤ 81 * Λ / 64 := by
    calc
      ‖D * Φ‖ = ‖(Λ : ℂ) + (D * Φ - (Λ : ℂ))‖ := by congr 1 <;> ring
      _ ≤ ‖(Λ : ℂ)‖ + ‖D * Φ - (Λ : ℂ)‖ := norm_add_le _ _
      _ ≤ Λ + 17 * Λ / 64 :=
        add_le_add (by rw [Complex.norm_of_nonneg hΛ]) hclose
      _ = 81 * Λ / 64 := by ring
  have hZDPhiNorm : ‖Z * D * Φ‖ ≤ ‖Z‖ * (81 * Λ / 64) := by
    calc
      ‖Z * D * Φ‖ = ‖Z * (D * Φ)‖ := by rw [mul_assoc]
      _ = ‖Z‖ * ‖D * Φ‖ := norm_mul _ _
      _ ≤ ‖Z‖ * (81 * Λ / 64) :=
        mul_le_mul_of_nonneg_left hDPhiNorm (norm_nonneg Z)
  have hnormC : ‖(Z * D - bias') * Φ - (W : ℂ) * S‖ ≤
      ‖Z‖ * (81 * Λ / 64) + 9 / 4 + Λ * ‖Z‖ / 24 := by
    rw [hCeq]
    calc
      ‖Z * D * Φ - bias' * Φ - (W : ℂ) * S‖ ≤
          ‖Z * D * Φ - bias' * Φ‖ + ‖(W : ℂ) * S‖ := norm_sub_le _ _
      _ ≤ (‖Z * D * Φ‖ + ‖bias' * Φ‖) + ‖(W : ℂ) * S‖ := by
        exact add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (‖Z‖ * (81 * Λ / 64) + 9 / 4) + Λ * ‖Z‖ / 24 := by
        exact add_le_add (add_le_add hZDPhiNorm hbiasNorm) hWnorm
  constructor
  · exact lt_of_lt_of_le hpositive hfinalLower
  · nlinarith [hnormC, hlarge]

end Hilbert16.Separation
