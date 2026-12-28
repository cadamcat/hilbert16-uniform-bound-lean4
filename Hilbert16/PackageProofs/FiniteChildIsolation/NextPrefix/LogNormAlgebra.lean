import Hilbert16.Blueprint.PacketBounds
/-!
# Logarithmic estimates for finite source products and sums

The positive logarithm of the norm controls multiplication, addition and
finite sums, including the exponential normalization.
Source: 03-separation.tex:174–205,379–411,1065–1116; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem logPlusNorm_mul_le (x y : ℂ) :
    logPlusNorm (x * y) ≤ logPlusNorm x + logPlusNorm y := by
  let X : ℝ := max 1 ‖x‖
  let Y : ℝ := max 1 ‖y‖
  have hX : 0 < X := by dsimp [X]; positivity
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hX1 : 1 ≤ X := le_max_left _ _
  have hY1 : 1 ≤ Y := le_max_left _ _
  have hnormx : ‖x‖ ≤ X := le_max_right _ _
  have hnormy : ‖y‖ ≤ Y := le_max_right _ _
  have hbound : max 1 ‖x * y‖ ≤ X * Y := by
    apply max_le
    · nlinarith [mul_nonneg (sub_nonneg.mpr hX1) (sub_nonneg.mpr hY1)]
    · rw [norm_mul]
      exact mul_le_mul hnormx hnormy (norm_nonneg _) hX.le
  calc
    logPlusNorm (x * y) = Real.log (max 1 ‖x * y‖) := rfl
    _ ≤ Real.log (X * Y) := Real.log_le_log (by positivity) hbound
    _ = Real.log X + Real.log Y := by rw [Real.log_mul hX.ne' hY.ne']
    _ = logPlusNorm x + logPlusNorm y := rfl

theorem logPlusNorm_add_le (x y : ℂ) :
    logPlusNorm (x + y) ≤ Real.log 2 + logPlusNorm x + logPlusNorm y := by
  let X : ℝ := max 1 ‖x‖
  let Y : ℝ := max 1 ‖y‖
  have hX : 0 < X := by dsimp [X]; positivity
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hX1 : 1 ≤ X := le_max_left _ _
  have hY1 : 1 ≤ Y := le_max_left _ _
  have hnormx : ‖x‖ ≤ X := le_max_right _ _
  have hnormy : ‖y‖ ≤ Y := le_max_right _ _
  have hbound : max 1 ‖x + y‖ ≤ 2 * X * Y := by
    apply max_le
    · nlinarith [mul_nonneg hX.le hY.le]
    · calc
        ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
        _ ≤ X + Y := add_le_add hnormx hnormy
        _ ≤ 2 * X * Y := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hX1) (sub_nonneg.mpr hY1)]
  calc
    logPlusNorm (x + y) = Real.log (max 1 ‖x + y‖) := rfl
    _ ≤ Real.log (2 * X * Y) := Real.log_le_log (by positivity) hbound
    _ = Real.log 2 + Real.log X + Real.log Y := by
      rw [show 2 * X * Y = 2 * (X * Y) by ring,
        Real.log_mul (by norm_num) (mul_ne_zero hX.ne' hY.ne'),
        Real.log_mul hX.ne' hY.ne']
      ring
    _ = Real.log 2 + logPlusNorm x + logPlusNorm y := by simp [logPlusNorm, X, Y]

theorem logPlusNorm_sum_finset_le {α : Type} [DecidableEq α]
    (s : Finset α) (f : α → ℂ) :
    logPlusNorm (∑ x ∈ s, f x) ≤
      (∑ x ∈ s, logPlusNorm (f x)) + (s.card : ℝ) * Real.log 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logPlusNorm]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        Finset.card_insert_of_notMem ha]
      calc
        logPlusNorm (f a + ∑ x ∈ s, f x) ≤
            Real.log 2 + logPlusNorm (f a) + logPlusNorm (∑ x ∈ s, f x) :=
          logPlusNorm_add_le _ _
        _ ≤ Real.log 2 + logPlusNorm (f a) +
              ((∑ x ∈ s, logPlusNorm (f x)) + (s.card : ℝ) * Real.log 2) := by
          have h := add_le_add_left ih (Real.log 2 + logPlusNorm (f a))
          calc
            _ = logPlusNorm (∑ x ∈ s, f x) +
                (Real.log 2 + logPlusNorm (f a)) := by ring
            _ ≤ ((∑ x ∈ s, logPlusNorm (f x)) + (s.card : ℝ) * Real.log 2) +
                (Real.log 2 + logPlusNorm (f a)) := h
            _ = _ := by ring
        _ = (logPlusNorm (f a) + ∑ x ∈ s, logPlusNorm (f x)) +
              ((s.card + 1 : ℕ) : ℝ) * Real.log 2 := by
          rw [Nat.cast_add, Nat.cast_one]
          ring

theorem logPlusNorm_nonneg (w : ℂ) : 0 ≤ logPlusNorm w :=
  Real.log_nonneg (le_max_left 1 ‖w‖)

theorem logPlusNorm_exp_le_re (w : ℂ) :
    logPlusNorm (Complex.exp w) ≤ max 0 w.re := by
  have hmax : max 1 (Real.exp w.re) ≤ Real.exp (max 0 w.re) := by
    apply max_le
    · exact Real.one_le_exp_iff.mpr (le_max_left 0 w.re)
    · exact Real.exp_le_exp.mpr (le_max_right 0 w.re)
  calc
    logPlusNorm (Complex.exp w) = Real.log (max 1 (Real.exp w.re)) := by
      simp [logPlusNorm, Complex.norm_exp]
    _ ≤ Real.log (Real.exp (max 0 w.re)) := Real.log_le_log (by positivity) hmax
    _ = max 0 w.re := Real.log_exp _

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
