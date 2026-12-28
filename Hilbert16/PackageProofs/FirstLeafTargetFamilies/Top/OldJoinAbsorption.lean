import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.BackgroundSensitivity
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.BandComparisons
/-!
# Absorbing later multipliers into an old join precision

A common small phase allowance pays both the old error multiplier and the
change of background in the new factor, leaving positive join precision.
Source: 03-separation.tex:270–294,1103–1116,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction

/-- The exact two-background identity retains a positive fraction of its
join precision when all later real phases have a common small allowance. -/
theorem leaf_two_background_join_decay (A B Z₁ Z₂ : ℂ)
    (a M η β J K₀ K₁ : ℝ)
    (hJ : 0 ≤ J) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁)
    (hη : 0 ≤ η) (hβ : 0 < β)
    (hbudget : (M + 2 * |a|) * η ≤ β / 4)
    (hsmall : |a| * η ≤ β / 4)
    (hold : ‖A - B‖ ≤ K₀ * Real.exp (-β * J))
    (hgrowth : ‖B‖ ≤ Real.exp (M * η * J))
    (hphase₁ : |Z₁.re| ≤ η * J)
    (hphase₂ : 0 ≤ Z₂.re ∧ Z₂.re ≤ 2 * η * J)
    (hscales : ‖Z₁ - Z₂‖ ≤ K₁ * Real.exp (-β / 2 * J)) :
    ‖(A - B) * Complex.exp ((a : ℂ) * Z₁) +
      B * (Complex.exp ((a : ℂ) * Z₁) - Complex.exp ((a : ℂ) * Z₂))‖ ≤
      (K₀ + |a| * K₁) * Real.exp (-(β / 4) * J) := by
  have hfirst : a * Z₁.re ≤ |a| * η * J := by
    calc
      a * Z₁.re ≤ |a * Z₁.re| := le_abs_self _
      _ = |a| * |Z₁.re| := abs_mul _ _
      _ ≤ |a| * (η * J) := mul_le_mul_of_nonneg_left hphase₁ (abs_nonneg _)
      _ = |a| * η * J := by ring
  have hre₁ : ((a : ℂ) * Z₁).re ≤ 2 * |a| * η * J := by
    rw [Complex.re_ofReal_mul]
    nlinarith [abs_nonneg a]
  have hre₂ : ((a : ℂ) * Z₂).re ≤ 2 * |a| * η * J := by
    rw [Complex.re_ofReal_mul]
    calc
      a * Z₂.re ≤ |a| * Z₂.re :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hphase₂.1
      _ ≤ |a| * (2 * η * J) := mul_le_mul_of_nonneg_left hphase₂.2 (abs_nonneg _)
      _ = 2 * |a| * η * J := by ring
  have hfactor : ‖Complex.exp ((a : ℂ) * Z₁) - Complex.exp ((a : ℂ) * Z₂)‖ ≤
      Real.exp (2 * |a| * η * J) * (|a| * K₁ * Real.exp (-β / 2 * J)) := by
    calc
      _ ≤ Real.exp (2 * |a| * η * J) * ‖(a : ℂ) * Z₁ - (a : ℂ) * Z₂‖ :=
        norm_exp_sub_exp_le_of_re_le hre₁ hre₂
      _ = Real.exp (2 * |a| * η * J) * (|a| * ‖Z₁ - Z₂‖) := by
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ Real.exp (2 * |a| * η * J) *
          (|a| * (K₁ * Real.exp (-β / 2 * J))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hscales (abs_nonneg _)) (Real.exp_pos _).le
      _ = _ := by ring
  have hterm₁ : ‖(A - B) * Complex.exp ((a : ℂ) * Z₁)‖ ≤
      K₀ * Real.exp (-(β / 4) * J) := by
    rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
    calc
      _ ≤ (K₀ * Real.exp (-β * J)) * Real.exp (a * Z₁.re) :=
        mul_le_mul_of_nonneg_right hold (Real.exp_pos _).le
      _ = K₀ * Real.exp (-β * J + a * Z₁.re) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hK₀
        apply Real.exp_le_exp.mpr
        have hb := mul_le_mul_of_nonneg_right hsmall hJ
        nlinarith
  have hterm₂ : ‖B * (Complex.exp ((a : ℂ) * Z₁) - Complex.exp ((a : ℂ) * Z₂))‖ ≤
      (|a| * K₁) * Real.exp (-(β / 4) * J) := by
    rw [norm_mul]
    calc
      _ ≤ Real.exp (M * η * J) *
          (Real.exp (2 * |a| * η * J) * (|a| * K₁ * Real.exp (-β / 2 * J))) :=
        mul_le_mul hgrowth hfactor (norm_nonneg _) (Real.exp_pos _).le
      _ = (|a| * K₁) * Real.exp (M * η * J + 2 * |a| * η * J - β / 2 * J) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]
        have hn : -(β / 2 * J) = -β / 2 * J := by ring
        rw [hn]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) hK₁)
        apply Real.exp_le_exp.mpr
        have hb := mul_le_mul_of_nonneg_right hbudget hJ
        nlinarith
  calc
    _ ≤ ‖(A - B) * Complex.exp ((a : ℂ) * Z₁)‖ +
        ‖B * (Complex.exp ((a : ℂ) * Z₁) - Complex.exp ((a : ℂ) * Z₂))‖ := norm_add_le _ _
    _ ≤ K₀ * Real.exp (-(β / 4) * J) +
        (|a| * K₁) * Real.exp (-(β / 4) * J) := add_le_add hterm₁ hterm₂
    _ = _ := by ring

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
