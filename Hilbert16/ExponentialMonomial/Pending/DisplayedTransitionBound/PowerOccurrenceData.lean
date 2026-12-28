import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Raw counts and exponent lower bounds of original finite powers -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d : ℕ}

namespace TaylorSeries

/-- A homogeneous raw factor count adds exactly through every original
truncated power. Zero coefficients retain the same combinatorial count. -/
theorem powTrunc_factor_count (X : TaylorSeries m d) (M : ℝ) (r : ℕ)
    (hX : ∀ p ∈ X, p.2.factors.length = r) (N : ℕ) :
    ∀ p ∈ powTrunc M X N, p.2.factors.length = N * r := by
  induction N with
  | zero =>
      intro p hp
      obtain rfl := List.mem_singleton.mp hp
      simp [TaylorTerm.one]
  | succ N ih =>
      intro p hp
      obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hp).1
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
      simp [TaylorTerm.mul, ih q hq, hX s hs, Nat.succ_mul]

/-- An arbitrary seed exponent lower bound adds through truncated powers;
no sentinel minimum or positivity hypothesis is used. -/
theorem powTrunc_lowerBound_of_seed (M : ℝ) (X : TaylorSeries m d)
    (a : ℝ) (hX : LowerBound a X) (N : ℕ) :
    LowerBound ((N : ℝ) * a) (powTrunc M X N) := by
  induction N with
  | zero => simpa [powTrunc] using (lowerBound_one : LowerBound 0 (one : TaylorSeries m d))
  | succ N ih =>
      have hh := lowerBound_mulTrunc (M := M) ih hX
      simpa [powTrunc, Nat.cast_add, add_mul, one_mul] using hh

/-- Every occurrence in a positive power has passed its original cutoff. -/
theorem powTrunc_mem_lt (M : ℝ) (X : TaylorSeries m d) (N : ℕ) (hN : 0 < N)
    (p : ℝ × TaylorTerm m d) (hp : p ∈ powTrunc M X N) : p.1 < M := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  exact of_decide_eq_true (List.mem_filter.mp hp).2

end TaylorSeries

end Hilbert16.ExponentialMonomial
