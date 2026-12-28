import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCap
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealClasses
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Separation.FreeGapPaths
/-!
# The logarithmic absorption bound of a cap

`min (1, x/y) S! 4^S (1 + C f plog f)^S ≤ K₁ plog N g` when `log y ≥ 3f/4`
and `g ≥ min (x, y) / 2`. Source: 02-flags.tex:432–447.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Set Filter
open scoped Topology

/-- The constant of the absorption bound. -/
def capConst (S : ℕ) (C : ℝ) (P : ℕ) : ℝ :=
  (S.factorial : ℝ) * 4 ^ S * (1 + C) ^ S * 2 ^ ((P + 1) * S) *
    (Real.exp 1 * ((P + 1) * S).factorial) * 2 ^ ((P + 1) * S)

theorem capConst_nonneg (S : ℕ) {C : ℝ} (hC : 0 ≤ C) (P : ℕ) : 0 ≤ capConst S C P := by
  unfold capConst; positivity

theorem cap_min_bound {x y g fc C : ℝ} {P S : ℕ} (hx : 1 ≤ x) (hy : 2 ≤ y) (hfc : 1 ≤ fc)
    (hC : 0 ≤ C) (hlog : 3 / 4 * fc ≤ Real.log y) (hg1 : 1 ≤ g) (hgxy : min x y ≤ 2 * g) :
    min 1 (x / y) * ((S.factorial : ℝ) * 4 ^ S * (1 + C * fc * plog P fc) ^ S) ≤
      capConst S C P * plog ((P + 1) * S) g := by
  set N := (P + 1) * S
  set K₀ : ℝ := (S.factorial : ℝ) * 4 ^ S * (1 + C) ^ S * 2 ^ N
  have hK₁ : capConst S C P = K₀ * (Real.exp 1 * N.factorial) * 2 ^ N := rfl
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  set Mc := C * fc * plog P fc with hMc
  set L : ℝ := (S.factorial : ℝ) * 4 ^ S * (1 + Mc) ^ S with hL_def
  have hMc0 : 0 ≤ Mc := by have := plog_nonneg hfc P; positivity
  have hL0 : 0 ≤ L := by positivity
  have hLy : L ≤ K₀ * (1 + Real.log y) ^ N := by
    have h1 : 1 + Mc ≤ (1 + C) * (1 + fc) ^ (P + 1) := by
      have := mul_plog_le hfc P
      have : Mc ≤ C * (1 + fc) ^ (P + 1) := by
        rw [hMc, mul_assoc]; exact mul_le_mul_of_nonneg_left this hC
      have : 1 ≤ (1 + fc) ^ (P + 1) := one_le_pow₀ (by linarith)
      nlinarith
    have h2 : 1 + fc ≤ 2 * (1 + Real.log y) := by linarith
    have h3 : (1 + Mc) ^ S ≤ ((1 + C) * (2 * (1 + Real.log y)) ^ (P + 1)) ^ S := by
      apply pow_le_pow_left₀ (by linarith)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      exact pow_le_pow_left₀ (by linarith) h2 _
    calc L ≤ (S.factorial : ℝ) * 4 ^ S * ((1 + C) * (2 * (1 + Real.log y)) ^ (P + 1)) ^ S :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by simp only [K₀, N]; rw [mul_pow, ← pow_mul, mul_pow, pow_mul, pow_mul]; ring
  rcases le_total x y with hxy | hxy
  · have hm : min 1 (x / y) ≤ x / y := min_le_right _ _
    have habs := Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Separation.logarithmic_absorption N hx hxy
    have hxg : x ≤ 2 * g := by rw [min_eq_left hxy] at hgxy; exact hgxy
    have hlx : (1 + Real.log x) ^ N ≤ 2 ^ N * plog N g := by
      rw [plog, ← mul_pow]
      exact pow_le_pow_left₀ (by linarith [Real.log_nonneg hx])
        (one_add_log_le_two_mul hx' hg1 hxg) N
    calc min 1 (x / y) * L ≤ x / y * (K₀ * (1 + Real.log y) ^ N) :=
          mul_le_mul hm hLy hL0 (div_nonneg hx'.le hy'.le)
      _ = K₀ * (x / y * (1 + Real.log y) ^ N) := by ring
      _ ≤ K₀ * (Real.exp 1 * N.factorial * (1 + Real.log x) ^ N) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
      _ ≤ K₀ * (Real.exp 1 * N.factorial * (2 ^ N * plog N g)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hlx (by positivity)
      _ = capConst S C P * plog N g := by rw [hK₁]; ring
  · have hm : min 1 (x / y) ≤ 1 := min_le_left _ _
    have hyg : y ≤ 2 * g := by rw [min_eq_right hxy] at hgxy; exact hgxy
    have hly : (1 + Real.log y) ^ N ≤ 2 ^ N * plog N g := by
      rw [plog, ← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (one_add_log_le_two_mul hy' hg1 hyg) N
    have hK : K₀ * 2 ^ N ≤ capConst S C P := by
      rw [hK₁]
      have : 1 ≤ Real.exp 1 * N.factorial := by
        have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
        have h2 : (1 : ℝ) ≤ N.factorial := by
          exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
        nlinarith
      have : 0 ≤ K₀ * 2 ^ N := by positivity
      nlinarith
    have hplg := one_le_plog hg1 N
    calc min 1 (x / y) * L ≤ 1 * (K₀ * (1 + Real.log y) ^ N) := mul_le_mul hm hLy hL0 zero_le_one
      _ ≤ K₀ * (2 ^ N * plog N g) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hly (by positivity)
      _ = K₀ * 2 ^ N * plog N g := by ring
      _ ≤ capConst S C P * plog N g := mul_le_mul_of_nonneg_right hK (by linarith)

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
