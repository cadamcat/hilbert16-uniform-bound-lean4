import Hilbert16.FlagPaths.TowerCompare
/-! # Uniform exponential comparison along a leading chain -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.FlagPaths

/-- A chain of positive exponential comparisons is bracketed by the two
iterated exponential levels based on the terminal logarithm. The numerical
floor depends only on the common link coefficients.
Source `02-flags.tex:323–336,409–424`. -/
theorem initialBoundary_chain_bounds {a b : ℝ} (aPositive : 0 < a) (bNonnegative : 0 ≤ b) :
    ∃ floor : ℝ, ∀ (s : ℕ → ℝ) (N : ℕ), floor ≤ s N →
      (∀ j, j < N → a * Real.exp (s (j + 1)) ≤ s j ∧ s j ≤ b * Real.exp (s (j + 1))) →
      ∀ r, r ≤ N → 2 * (Real.exp^[r]) (s N / 2) ≤ s (N - r) ∧
        s (N - r) ≤ (Real.exp^[r]) (2 * s N) / 2 := by
  let floor := max 0 (max (2 * Real.log (2 / a)) (Real.log (2 * b + 1)))
  refine ⟨floor, ?_⟩
  intro s N large links r
  have fNonnegative : 0 ≤ s N := (le_max_left _ _).trans large
  have slowFloor : Real.log (2 / a) ≤ s N / 2 := by
    have h := (le_max_left (2 * Real.log (2 / a)) (Real.log (2 * b + 1))).trans
      ((le_max_right 0 _).trans large)
    linarith
  have fastFloor : Real.log (2 * b + 1) ≤ s N :=
    (le_max_right _ _).trans ((le_max_right 0 _).trans large)
  induction r with
  | zero =>
    intro _
    simp only [Function.iterate_zero, id_eq, Nat.sub_zero]
    constructor <;> linarith
  | succ r ih =>
    intro hr
    let k := N - (r + 1)
    let slow := (Real.exp^[r]) (s N / 2)
    let fast := (Real.exp^[r]) (2 * s N)
    have kNext : k + 1 = N - r := by dsimp [k]; omega
    obtain ⟨below, above⟩ := ih (by omega)
    have link := links k (by dsimp [k]; omega)
    rw [kNext] at link
    have slowExp : 2 / a ≤ Real.exp slow := by
      have h := Real.exp_le_exp.mpr (slowFloor.trans (exp_iter_ge _ r))
      rwa [Real.exp_log (by positivity)] at h
    have fastExp : 2 * b ≤ Real.exp (fast / 2) := by
      have half : s N ≤ fast / 2 := by
        have h := exp_iter_ge (2 * s N) r
        change 2 * s N ≤ fast at h
        linarith
      have h := Real.exp_le_exp.mpr (fastFloor.trans half)
      rw [Real.exp_log (by positivity)] at h
      linarith
    have slowDouble : Real.exp (2 * slow) = Real.exp slow * Real.exp slow := by
      rw [two_mul, Real.exp_add]
    have fastDouble : Real.exp fast = Real.exp (fast / 2) * Real.exp (fast / 2) := by
      rw [← Real.exp_add]
      ring_nf
    have slowPay : 2 ≤ a * Real.exp slow := by
      simpa only [mul_comm] using (div_le_iff₀ aPositive).mp slowExp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    constructor
    · calc
        2 * Real.exp slow ≤ (a * Real.exp slow) * Real.exp slow :=
          mul_le_mul_of_nonneg_right slowPay (Real.exp_pos _).le
        _ = a * Real.exp (2 * slow) := by rw [slowDouble]; ring
        _ ≤ a * Real.exp (s (N - r)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr below) aPositive.le
        _ ≤ s k := link.1
    · calc
        s k ≤ b * Real.exp (s (N - r)) := link.2
        _ ≤ b * Real.exp (fast / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr above) bNonnegative
        _ ≤ Real.exp fast / 2 := by
          rw [fastDouble]
          nlinarith only [mul_le_mul_of_nonneg_right fastExp (Real.exp_pos (fast / 2)).le]

#print axioms initialBoundary_chain_bounds

end Hilbert16.FramePolynomial.ChartRoomAssembly
