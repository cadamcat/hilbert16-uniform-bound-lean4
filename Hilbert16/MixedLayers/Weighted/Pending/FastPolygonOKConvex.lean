import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCentralPassage.Polygon
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem weighted_combo_lt {a b u v c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hu : u < c) (hv : v < c) : a * u + b * v < c := by
  by_cases ha0 : a = 0
  · subst a
    have hb1 : b = 1 := by simpa using hab
    subst b
    simpa using hv
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h₁ := mul_lt_mul_of_pos_left hu ha_pos
    have h₂ : b * v ≤ b * c := mul_le_mul_of_nonneg_left hv.le hb
    have hconst : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith

private theorem weighted_combo_gt {a b u v c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hu : c < u) (hv : c < v) : c < a * u + b * v := by
  by_cases ha0 : a = 0
  · subst a
    have hb1 : b = 1 := by simpa using hab
    subst b
    simpa using hv
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h₁ := mul_lt_mul_of_pos_left hu ha_pos
    have h₂ : b * c ≤ b * v := mul_le_mul_of_nonneg_left hv.le hb
    have hconst : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith

private theorem complex_re_smul_add (z w : ℂ) (a b : ℝ) :
    (a • z + b • w).re = a * z.re + b * w.re := by
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

private theorem complex_im_smul_add (z w : ℂ) (a b : ℝ) :
    (a • z + b • w).im = a * z.im + b * w.im := by
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]

private theorem complex_re_mul_smul_add (c z w : ℂ) (a b : ℝ) :
    (c * (a • z + b • w)).re = a * (c * z).re + b * (c * w).re := by
  have h₁ : c * (a • z) = a • (c * z) := by
    simp only [Complex.real_smul]
    ring
  have h₂ : c * (b • w) = b • (c * w) := by
    simp only [Complex.real_smul]
    ring
  calc
    (c * (a • z + b • w)).re = (c * (a • z) + c * (b • w)).re := by rw [mul_add]
    _ = (a • (c * z) + b • (c * w)).re := by rw [h₁, h₂]
    _ = a * (c * z).re + b * (c * w).re := by
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]

private theorem strict_sector_of_linear_bounds {u r : ℝ}
    (h₁ : 2 * u < r) (h₂ : -2 * u < r) : 2 * |u| < r := by
  have habs : |2 * u| < r := (abs_lt).2 ⟨by linarith, h₁⟩
  calc
    2 * |u| = |2 * u| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ < r := habs

/- Proof sketch. For fixed `L, W` every clause is either independent of `σ`, a strict real-linear inequality in `σ`
(`Re (W/L * σ_k)`, `Re (W - W/L (σ₁ + σ₂))`, `Re σ_k` against constants, `2 (Re σ₁ + Re σ₂) < Re L`), or the convex cone
`2 |Im σ_k| < Re σ_k` (`|·|` is convex). Intersections of convex sets are convex (`Convex.inter`, `convex_halfSpace_lt`-type
lemmas, or directly from the definition with `a + b = 1`). -/
/-- For fixed clocks the admissible offsets form a convex set. -/
theorem convex_mixedFastPolygonOK (S : MixedSpec) (L W : ℂ) :
    Convex ℝ {σ : ℂ × ℂ | MixedFastPolygonOK S L W σ} := by
  intro x hx y hy a b ha hb hab
  let z : ℂ × ℂ := a • x + b • y
  have hz₁ : z.1 = a • x.1 + b • y.1 := rfl
  have hz₂ : z.2 = a • x.2 + b • y.2 := rfl
  have hz₁re : z.1.re = a * x.1.re + b * y.1.re := by rw [hz₁]; exact complex_re_smul_add _ _ _ _
  have hz₂re : z.2.re = a * x.2.re + b * y.2.re := by rw [hz₂]; exact complex_re_smul_add _ _ _ _
  have hz₁im : z.1.im = a * x.1.im + b * y.1.im := by rw [hz₁]; exact complex_im_smul_add _ _ _ _
  have hz₂im : z.2.im = a * x.2.im + b * y.2.im := by rw [hz₂]; exact complex_im_smul_add _ _ _ _
  change MixedFastPolygonOK S L W x at hx
  change MixedFastPolygonOK S L W y at hy
  rcases hx with ⟨hclock, hx₁, hx₂, hx₃, hx₄, hx₅, hx₆, hx₇, hx₈⟩
  rcases hy with ⟨_, hy₁, hy₂, hy₃, hy₄, hy₅, hy₆, hy₇, hy₈⟩
  have hlin₁ : (W / L * z.1).re = a * (W / L * x.1).re + b * (W / L * y.1).re := by
    rw [hz₁]
    exact complex_re_mul_smul_add (W / L) x.1 y.1 a b
  have hlin₂ : (W / L * z.2).re = a * (W / L * x.2).re + b * (W / L * y.2).re := by
    rw [hz₂]
    exact complex_re_mul_smul_add (W / L) x.2 y.2 a b
  have hsum : (a • x.1 + b • y.1) + (a • x.2 + b • y.2) =
      a • (x.1 + x.2) + b • (y.1 + y.2) := by
    rw [smul_add, smul_add]
    abel
  have hlin₃ : (W - W / L * (z.1 + z.2)).re =
      a * (W - W / L * (x.1 + x.2)).re + b * (W - W / L * (y.1 + y.2)).re := by
    rw [hz₁, hz₂, hsum]
    calc
      (W - W / L * (a • (x.1 + x.2) + b • (y.1 + y.2))).re =
          W.re - (W / L * (a • (x.1 + x.2) + b • (y.1 + y.2))).re := by rw [Complex.sub_re]
      _ = W.re - (a * (W / L * (x.1 + x.2)).re + b * (W / L * (y.1 + y.2)).re) := by
        rw [complex_re_mul_smul_add]
      _ = a * (W - W / L * (x.1 + x.2)).re +
          b * (W - W / L * (y.1 + y.2)).re := by
        simp only [Complex.sub_re]
        have hW : W.re = a * W.re + b * W.re := by
          rw [← add_mul, hab, one_mul]
        nlinarith [hW]
  have hlin₉ : 2 * (z.1.re + z.2.re) =
      a * (2 * (x.1.re + x.2.re)) + b * (2 * (y.1.re + y.2.re)) := by
    rw [hz₁re, hz₂re]
    ring
  have hx₄lo : 0 < x.1.re - 2 * x.1.im := by
    have h := le_abs_self x.1.im
    linarith [hx₄]
  have hy₄lo : 0 < y.1.re - 2 * y.1.im := by
    have h := le_abs_self y.1.im
    linarith [hy₄]
  have hx₄hi : 0 < x.1.re + 2 * x.1.im := by
    have h := neg_le_abs x.1.im
    linarith [hx₄]
  have hy₄hi : 0 < y.1.re + 2 * y.1.im := by
    have h := neg_le_abs y.1.im
    linarith [hy₄]
  have hx₅lo : 0 < x.2.re - 2 * x.2.im := by
    have h := le_abs_self x.2.im
    linarith [hx₅]
  have hy₅lo : 0 < y.2.re - 2 * y.2.im := by
    have h := le_abs_self y.2.im
    linarith [hy₅]
  have hx₅hi : 0 < x.2.re + 2 * x.2.im := by
    have h := neg_le_abs x.2.im
    linarith [hx₅]
  have hy₅hi : 0 < y.2.re + 2 * y.2.im := by
    have h := neg_le_abs y.2.im
    linarith [hy₅]
  have hz₁lo_affine : z.1.re - 2 * z.1.im =
      a * (x.1.re - 2 * x.1.im) + b * (y.1.re - 2 * y.1.im) := by
    rw [hz₁re, hz₁im]
    ring
  have hz₁hi_affine : z.1.re + 2 * z.1.im =
      a * (x.1.re + 2 * x.1.im) + b * (y.1.re + 2 * y.1.im) := by
    rw [hz₁re, hz₁im]
    ring
  have hz₂lo_affine : z.2.re - 2 * z.2.im =
      a * (x.2.re - 2 * x.2.im) + b * (y.2.re - 2 * y.2.im) := by
    rw [hz₂re, hz₂im]
    ring
  have hz₂hi_affine : z.2.re + 2 * z.2.im =
      a * (x.2.re + 2 * x.2.im) + b * (y.2.re + 2 * y.2.im) := by
    rw [hz₂re, hz₂im]
    ring
  have hz₁lo : 0 < z.1.re - 2 * z.1.im := by
    rw [hz₁lo_affine]
    exact weighted_combo_gt ha hb hab hx₄lo hy₄lo
  have hz₁hi : 0 < z.1.re + 2 * z.1.im := by
    rw [hz₁hi_affine]
    exact weighted_combo_gt ha hb hab hx₄hi hy₄hi
  have hz₂lo : 0 < z.2.re - 2 * z.2.im := by
    rw [hz₂lo_affine]
    exact weighted_combo_gt ha hb hab hx₅lo hy₅lo
  have hz₂hi : 0 < z.2.re + 2 * z.2.im := by
    rw [hz₂hi_affine]
    exact weighted_combo_gt ha hb hab hx₅hi hy₅hi
  have hz₁sector : 2 * |z.1.im| < z.1.re := by
    apply strict_sector_of_linear_bounds
    · linarith [hz₁lo]
    · linarith [hz₁hi]
  have hz₂sector : 2 * |z.2.im| < z.2.re := by
    apply strict_sector_of_linear_bounds
    · linarith [hz₂lo]
    · linarith [hz₂hi]
  change MixedFastPolygonOK S L W z
  refine ⟨hclock,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlin₁]
    exact weighted_combo_gt ha hb hab hx₁ hy₁
  · rw [hlin₂]
    exact weighted_combo_gt ha hb hab hx₂ hy₂
  · rw [hlin₃]
    exact weighted_combo_gt ha hb hab hx₃ hy₃
  · exact hz₁sector
  · exact hz₂sector
  · rw [hz₁re]
    exact weighted_combo_gt ha hb hab hx₆ hy₆
  · rw [hz₂re]
    exact weighted_combo_gt ha hb hab hx₇ hy₇
  · rw [hlin₉]
    exact weighted_combo_lt ha hb hab hx₈ hy₈

end Hilbert16.MixedLayers
