import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.TaylorMinExponentLowerBound
import Hilbert16.ExponentialMonomial.Pending.TaylorPositiveMinExponent
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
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

/-- Every repeated positive seed below the cutoff appears with a nonzero
factorial coefficient in the original finite exponential. -/
theorem expTrunc_repeated_seed
    (X : TaylorSeries m d) (hX : Positive X) (M a : ℝ) (τ : TaylorTerm m d)
    (hτ : (a, τ) ∈ X) (hc : τ.coeff ≠ 0)
    (N : ℕ) (hN : (N : ℝ) * a < M) :
    ∃ σ : TaylorTerm m d, ((N : ℝ) * a, σ) ∈ expTrunc M X ∧
      σ.coeff ≠ 0 ∧ σ.factors.length = N * τ.factors.length := by
  cases N with
  | zero =>
      refine ⟨TaylorTerm.one, ?_, ?_, ?_⟩
      · apply List.mem_append_left
        simp [one]
      · simp [TaylorTerm.one]
      · simp [TaylorTerm.one]
  | succ N =>
      have hmin : minExponent X ≤ a := minExponent_lowerBound X (a, τ) hτ
      have hminpos := minExponent_pos X hX
      have horder : N < taylorDegree M X := by
        have hmul : ((N + 1 : ℕ) : ℝ) * minExponent X < M :=
          (mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg _)).trans_lt hN
        have hceil := Nat.le_ceil (M / minExponent X)
        have hdiv := (lt_div_iff₀ hminpos).mpr hmul
        have hn : (N : ℝ) < (Nat.ceil (M / minExponent X) : ℝ) := by
          push_cast at hdiv
          linarith
        have hn' := Nat.cast_lt.mp hn
        unfold taylorDegree
        omega
      obtain ⟨σ, hσ, hσc, hσn⟩ := powTrunc_repeated_seed X M a τ (hX _ hτ) hτ hc (N + 1) hN
      refine ⟨σ.smul ((Nat.factorial (N + 1) : ℂ)⁻¹), ?_, ?_, hσn⟩
      · apply List.mem_append_right
        apply List.mem_flatMap.mpr
        refine ⟨N, List.mem_range.mpr horder, List.mem_map.mpr ?_⟩
        exact ⟨(((N + 1 : ℕ) : ℝ) * a, σ), hσ, rfl⟩
      · exact mul_ne_zero (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (N + 1))) hσc

end TaylorSeries

end Hilbert16.ExponentialMonomial
