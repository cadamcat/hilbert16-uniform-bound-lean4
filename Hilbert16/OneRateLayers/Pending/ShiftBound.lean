import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Moduli of shift monomials
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

/- Proof sketch. `Complex.norm_exp`: `‖flagShiftFrom E j ν x‖ = Real.exp (-(∑ l, if j ≤ l then ν l * Re Z_l else 0))` (`Complex.re_sum`, `Complex.mul_re` with `ν l` real). Bound the negated sum by `∑ l, |ν l| * s` termwise: for `j ≤ l`, `-ν l Re Z_l ≤ |ν l| |Re Z_l| ≤ |ν l| s` (`hs`); otherwise `0 ≤ |ν l| s` (`hs0`). `Real.exp_le_exp`, `Finset.sum_mul`. -/
/-- A shift monomial from node `j` on has modulus at most `exp (|ν|₁ s)` when the real parts of the scales from node `j` on are at most `s` in modulus. -/
theorem norm_flagShiftFrom_le (E : FlagChartExtension C) (j : ℕ) (ν : Space m)
    (x : ComplexSpace (n + k)) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ l : Fin m, j ≤ l.val → |(flagScales E x l).re| ≤ s) :
    ‖flagShiftFrom E j ν x‖ ≤ Real.exp ((∑ l, |ν l|) * s) := by
  have hnormArg :
      (-(∑ l : Fin m, if j ≤ l.val then (ν l : ℂ) * flagScales E x l else 0)).re =
        ∑ l : Fin m, if j ≤ l.val then -ν l * (flagScales E x l).re else 0 := by
    rw [Complex.neg_re, Complex.re_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hj : j ≤ l.val
    · simp only [hj, ↓reduceIte, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      ring
    · simp [hj]
  have hnorm : ‖flagShiftFrom E j ν x‖ =
      Real.exp (∑ l : Fin m, if j ≤ l.val then -ν l * (flagScales E x l).re else 0) := by
    unfold flagShiftFrom
    rw [Complex.norm_exp, hnormArg]
  have hsum : (∑ l : Fin m, if j ≤ l.val then -ν l * (flagScales E x l).re else 0) ≤
      ∑ l : Fin m, |ν l| * s := by
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases hj : j ≤ l.val
    · simp only [hj, ↓reduceIte]
      have h1 : -ν l * (flagScales E x l).re ≤ |ν l| * |(flagScales E x l).re| := by
        rw [neg_mul, ← abs_mul]
        exact neg_le_abs _
      have h2 : |ν l| * |(flagScales E x l).re| ≤ |ν l| * s :=
        mul_le_mul_of_nonneg_left (hs l hj) (abs_nonneg _)
      linarith
    · simp only [hj, ↓reduceIte]
      exact mul_nonneg (abs_nonneg _) hs0
  rw [hnorm]
  apply Real.exp_le_exp.mpr
  rw [Finset.sum_mul]
  exact hsum

end Hilbert16.OneRateLayers
