import Mathlib.Analysis.SpecialFunctions.Exp
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.RayDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.TailDefs
/-!
# The exponential over the pole product along a large arc
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Complex

/- Proof sketch. At `y ∈ [θ₁, θ₂]`, `s = V + R exp (y I)` has `‖s + a j‖ ≥ R - ‖V‖ - ‖a j‖ ≥ R/2` (`hfar`,
`norm_add_le`-type triangle inequalities, `‖exp (y I)‖ = 1`), so `‖∏ (s + a j)⁻¹‖ ≤ (2/R)^(r+1)`
(`Finset.prod_le_prod`, `Finset.prod_const`, `Finset.card_fin`), and the integrand of `sectorArc` has norm
`≤ exp D * (2/R)^(r+1) * R = 2 exp D (2/R)^r`. Budget: `(2/R)^r ≤ (32/(9 f))^r / r!` since
`r! ≤ r^r` (`Nat.factorial_le_pow`) and `9/16 f r ≤ R` give `r! (2/R)^r ≤ (2 r/R)^r ≤ (32/(9 f))^r` (case `r = 0`
separately). Then `intervalIntegral.norm_integral_le_of_norm_le_const`. -/
/-- Along an arc of radius `R` about `V` with `‖V‖ + ‖a j‖ ≤ R/2` for every cost, `9/16 f r ≤ R` and `Re (s L) ≤ D`,
the arc integral of the exponential over the pole product is at most `2 (θ₂ - θ₁) e^D` times the factorial budget. -/
theorem norm_sectorArc_expProd_le_of_large (r : ℕ) (a : Fin (r + 1) → ℂ) (L V : ℂ) {f R θ₁ θ₂ D : ℝ}
    (hf : 0 < f) (hR : 0 < R) (hθ : θ₁ ≤ θ₂) (hfar : ∀ j, ‖V‖ + ‖a j‖ ≤ R / 2) (hRr : 9 / 16 * f * r ≤ R)
    (hdecay : ∀ y ∈ Set.Icc θ₁ θ₂, ((V + (R : ℂ) * exp ((y : ℂ) * I)) * L).re ≤ D) :
    ‖sectorArc (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) V R θ₁ θ₂‖ ≤
      2 * (θ₂ - θ₁) * Real.exp D * smallTailBudget f r := by
  -- The arc points have modulus `R`, and each pole `V + R e^{yI} + a j` has modulus at least `R/2`.
  have hnorm_w : ∀ y : ℝ, ‖(R : ℂ) * exp ((y : ℂ) * I)‖ = R := by
    intro y
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hlow : ∀ y : ℝ, ∀ j, R / 2 ≤ ‖V + (R : ℂ) * exp ((y : ℂ) * I) + a j‖ := by
    intro y j
    have hA := norm_sub_le (V + (R : ℂ) * exp ((y : ℂ) * I) + a j - V) (a j)
    have hB := norm_sub_le (V + (R : ℂ) * exp ((y : ℂ) * I) + a j) V
    have hC : V + (R : ℂ) * exp ((y : ℂ) * I) + a j - V - a j = (R : ℂ) * exp ((y : ℂ) * I) := by ring
    rw [hC, hnorm_w y] at hA
    have hfarj := hfar j
    linarith
  -- The inverse pole product is at most `(2/R)^(r+1)` on the arc.
  have hprod : ∀ y : ℝ, ∏ j, ‖(V + (R : ℂ) * exp ((y : ℂ) * I) + a j)⁻¹‖ ≤ (2 / R) ^ (r + 1) := by
    intro y
    have hpos : 0 < R / 2 := by linarith
    calc ∏ j, ‖(V + (R : ℂ) * exp ((y : ℂ) * I) + a j)⁻¹‖
        ≤ ∏ _j : Fin (r + 1), (2 / R) := by
          apply Finset.prod_le_prod₀
          · intro j _
            exact norm_nonneg _
          · intro j _
            rw [norm_inv]
            calc ‖V + (R : ℂ) * exp ((y : ℂ) * I) + a j‖⁻¹ ≤ (R / 2)⁻¹ := inv_anti₀ hpos (hlow y j)
              _ = 2 / R := inv_div _ _
      _ = (2 / R) ^ (r + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Pointwise bound of the integrand on the arc.
  have hid : (2 / R) ^ (r + 1) * R = 2 * (2 / R) ^ r := by
    have h2R : 2 / R * R = 2 := div_mul_cancel₀ 2 hR.ne'
    calc (2 / R) ^ (r + 1) * R = (2 / R) ^ r * (2 / R * R) := by ring
      _ = 2 * (2 / R) ^ r := by rw [h2R]; ring
  have hbudget : (2 / R) ^ r ≤ smallTailBudget f r := by
    unfold smallTailBudget
    have hfact : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    rw [le_div_iff₀ hfact]
    have hfac_le : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
    have hdiv : 2 * (r : ℝ) / R ≤ 32 / (9 * f) := by
      rw [div_le_div_iff₀ hR (mul_pos (by norm_num) hf)]
      nlinarith [hRr]
    calc (2 / R) ^ r * (r.factorial : ℝ) ≤ (2 / R) ^ r * (r : ℝ) ^ r :=
          mul_le_mul_of_nonneg_left hfac_le (pow_nonneg (div_nonneg (by norm_num) hR.le) r)
      _ = (2 * (r : ℝ) / R) ^ r := by rw [← mul_pow]; congr 1; ring
      _ ≤ (32 / (9 * f)) ^ r :=
          pow_le_pow_left₀ (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg r)) hR.le) hdiv r
  have hbound : ∀ y ∈ Set.uIoc θ₁ θ₂,
      ‖(exp ((V + (R : ℂ) * exp ((y : ℂ) * I)) * L) * ∏ j, (V + (R : ℂ) * exp ((y : ℂ) * I) + a j)⁻¹) *
        ((R : ℂ) * exp ((y : ℂ) * I))‖ ≤ 2 * Real.exp D * (2 / R) ^ r := by
    intro y hy
    rw [Set.uIoc_of_le hθ] at hy
    have hd : ((V + (R : ℂ) * exp ((y : ℂ) * I)) * L).re ≤ D := hdecay y ⟨hy.1.le, hy.2⟩
    rw [norm_mul, norm_mul, Complex.norm_exp, norm_prod, hnorm_w y]
    have hexp : Real.exp ((V + (R : ℂ) * exp ((y : ℂ) * I)) * L).re ≤ Real.exp D := Real.exp_le_exp.mpr hd
    calc Real.exp ((V + (R : ℂ) * exp ((y : ℂ) * I)) * L).re * (∏ j, ‖(V + (R : ℂ) * exp ((y : ℂ) * I) + a j)⁻¹‖) * R
        ≤ Real.exp D * (2 / R) ^ (r + 1) * R :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hexp (hprod y) (Finset.prod_nonneg fun j _ => norm_nonneg _) (Real.exp_pos D).le)
            hR.le
      _ = 2 * Real.exp D * (2 / R) ^ r := by
          calc Real.exp D * (2 / R) ^ (r + 1) * R = Real.exp D * ((2 / R) ^ (r + 1) * R) := by ring
            _ = 2 * Real.exp D * (2 / R) ^ r := by rw [hid]; ring
  unfold sectorArc
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hθ)]
  have hK : 0 ≤ 2 * Real.exp D * (θ₂ - θ₁) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos D).le) (sub_nonneg.mpr hθ)
  nlinarith [mul_le_mul_of_nonneg_left hbudget hK]

end Hilbert16.MixedLayers
