import Hilbert16.ExponentialMonomial.Pending.TaylorDegreeGap
import Hilbert16.ExponentialMonomial.Pending.TaylorPositiveMinExponent
import Hilbert16.ExponentialMonomial.Pending.TaylorPowerMinExponentBound
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueAppend
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueMul
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueOne
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueSmul
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueTruncate
import Hilbert16.ExponentialMonomial.Pending.TaylorTermValueMul
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
/-! # Fixed multiplication boundaries of positive exponential series -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d : ℕ}

/-- Truncated powers vanish once their positive support passes the cutoff. -/
theorem TaylorSeries.powTrunc_eq_nil_of_degree_le (M : ℝ) (X : TaylorSeries m d)
    (hX : Positive X) (n : ℕ) (hn : taylorDegree M X ≤ n) : powTrunc M X n = [] := by
  have hn0 : 0 < n := by
    have : 0 < taylorDegree M X := by unfold taylorDegree; omega
    omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn0)
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  have hpM : p.1 < M := of_decide_eq_true (List.mem_filter.mp hp).2
  have hpL := powTrunc_minExponent_lowerBound M X (r + 1) p hp
  have hgap := cutoff_lt_degree_minExponent M X hX
  have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (minExponent_pos X hX).le
  linarith

private theorem value_flatMap_local (v : TermValuation m d) (Z : ℂ)
    {α : Type*} (L : List α) (f : α → TaylorSeries m d) :
    TaylorSeries.value v Z (L.flatMap f) = (L.map fun a => TaylorSeries.value v Z (f a)).sum := by
  induction L with
  | nil => simp [TaylorSeries.value]
  | cons a L ih => simp only [List.flatMap_cons, TaylorSeries.value_append, ih, List.map_cons, List.sum_cons]

private theorem range_sum_eq_finset (N : ℕ) (f : ℕ → ℂ) :
    ((List.range N).map f).sum = ∑ n ∈ Finset.range N, f n := by
  induction N with
  | zero => simp
  | succ N ih => simp [List.range_succ, ih, Finset.sum_range_succ]

private theorem range_sum_initial (D N : ℕ) (hDN : D ≤ N) (f : ℕ → ℂ)
    (hzero : ∀ n, D ≤ n → f n = 0) :
    (∑ n ∈ Finset.range N, f n) = ∑ n ∈ Finset.range D, f n := by
  induction N with
  | zero =>
      have : D = 0 := by omega
      subst D
      rfl
  | succ N ih =>
      by_cases h : D ≤ N
      · rw [Finset.sum_range_succ, ih h, hzero N h, add_zero]
      · have : D = N + 1 := by omega
        subst D
        rfl

/-- The original exponential value can be padded to any higher analytic
order. All added terms are zero truncated powers, with the same valuation. -/
theorem TaylorSeries.expTrunc_value_padded (v : TermValuation m d) (Z : ℂ)
    (M : ℝ) (X : TaylorSeries m d) (hX : Positive X) (N : ℕ)
    (hN : taylorDegree M X + 1 ≤ N) :
    value v Z (expTrunc M X) =
      ∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹) * value v Z (powTrunc M X n) := by
  let J := taylorDegree M X
  let f : ℕ → ℂ := fun n => ((n.factorial : ℂ)⁻¹) * value v Z (powTrunc M X n)
  have hpadded : (∑ n ∈ Finset.range N, f n) = ∑ n ∈ Finset.range (J + 1), f n :=
    range_sum_initial (J + 1) N hN f (by
      intro n hn
      dsimp only [f]
      rw [show powTrunc M X n = [] from powTrunc_eq_nil_of_degree_le M X hX n (by dsimp [J] at hn; omega)]
      simp [value])
  rw [hpadded, Finset.sum_range_succ']
  simp only [expTrunc, value_append, value_one]
  have hexp : value v Z (expSubOne M X) = ∑ n ∈ Finset.range J, f (n + 1) := by
    rw [expSubOne, value_flatMap_local]
    simp_rw [value_smul]
    exact range_sum_eq_finset J _
  rw [hexp]
  simp [f, powTrunc, value_one, add_comm]

/-- The exact error at a power propagates by multiplying the aggregate
increment and adding only the next truncated multiplication boundary. -/
theorem TaylorSeries.powTrunc_error_step (v : TermValuation m d) (Z : ℂ)
    (M : ℝ) (X : TaylorSeries m d) (n : ℕ) :
    value v Z X ^ (n + 1) - value v Z (powTrunc M X (n + 1)) =
      (value v Z X ^ n - value v Z (powTrunc M X n)) * value v Z X +
        (value v Z (mul (powTrunc M X n) X) -
          value v Z (truncate M (mul (powTrunc M X n) X))) := by
  simp only [powTrunc, mulTrunc, value_mul, pow_succ]
  ring

end Hilbert16.ExponentialMonomial
