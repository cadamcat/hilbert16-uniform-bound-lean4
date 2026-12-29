import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.Pending.TaylorPositiveMinExponent
/-! # Original positive seed occurrences in finite exponential powers -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d : ℕ}

namespace TaylorSeries

/-- An individual nonzero seed can be repeated below the cutoff. The
witness retains its exact multiplicity and raw factor count. -/
theorem powTrunc_repeated_seed
    (X : TaylorSeries m d) (M a : ℝ) (τ : TaylorTerm m d)
    (ha : 0 < a) (hτ : (a, τ) ∈ X) (hc : τ.coeff ≠ 0)
    (N : ℕ) (hN : (N : ℝ) * a < M) :
    ∃ σ : TaylorTerm m d, ((N : ℝ) * a, σ) ∈ powTrunc M X N ∧
      σ.coeff ≠ 0 ∧ σ.factors.length = N * τ.factors.length := by
  induction N with
  | zero =>
      refine ⟨TaylorTerm.one, ?_, ?_, ?_⟩
      · simp [powTrunc, one]
      · simp [TaylorTerm.one]
      · simp [TaylorTerm.one]
  | succ N ih =>
      have hprev : (N : ℝ) * a < M := by
        push_cast at hN
        nlinarith
      obtain ⟨σ, hσ, hσc, hσn⟩ := ih hprev
      have he : (N : ℝ) * a + a = ((N + 1 : ℕ) : ℝ) * a := by push_cast; ring
      refine ⟨σ.mul τ, ?_, mul_ne_zero hσc hc, ?_⟩
      · apply List.mem_filter.mpr
        refine ⟨?_, by simpa using hN⟩
        apply List.mem_flatMap.mpr
        refine ⟨((N : ℝ) * a, σ), hσ, List.mem_map.mpr ?_⟩
        exact ⟨(a, τ), hτ, by simp only [he]⟩
      · simp only [TaylorTerm.mul, List.length_append, hσn, Nat.succ_mul]

end TaylorSeries

end Hilbert16.ExponentialMonomial
