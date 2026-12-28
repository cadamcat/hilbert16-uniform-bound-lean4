import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundSeedOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PowerBoundaryAlgebra
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Individual power occurrences in finite positive exponentials -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial.TaylorSeries

variable {m d : ℕ}

/-- The linear term of the original finite exponential retains every
input occurrence below the cutoff, with its literal coefficient term. -/
theorem expSubOne_linear_occurrence (X : TaylorSeries m d) (M a : ℝ)
    (σ : TaylorTerm m d) (ha : a < M) (hσ : (a, σ) ∈ X) :
    (a, σ) ∈ expSubOne M X := by
  have hpower : (a, σ) ∈ powTrunc M X 1 := by
    apply List.mem_filter.mpr
    refine ⟨?_, by simpa using ha⟩
    simpa only [powTrunc, one, zero_add, TaylorTerm.one_mul] using
      mul_occurrence (List.mem_singleton_self (0, TaylorTerm.one)) hσ
  have hdegree : 0 < taylorDegree M X := by unfold taylorDegree; omega
  apply List.mem_flatMap.mpr
  refine ⟨0, List.mem_range.mpr hdegree, List.mem_map.mpr ?_⟩
  refine ⟨(a, σ), hpower, ?_⟩
  cases σ
  simp [TaylorTerm.smul]

theorem expTrunc_linear_occurrence (X : TaylorSeries m d) (M a : ℝ)
    (σ : TaylorTerm m d) (ha : a < M) (hσ : (a, σ) ∈ X) :
    (a, σ) ∈ expTrunc M X :=
  List.mem_append_right _ (expSubOne_linear_occurrence X M a σ ha hσ)

/-- Every nonempty retained positive power occurs at its original factorial
coefficient. A power beyond the formal degree would already be empty. -/
theorem powTrunc_occurs_expSubOne (X : TaylorSeries m d) (hX : Positive X)
    (M : ℝ) (N : ℕ) (a : ℝ) (σ : TaylorTerm m d)
    (hσ : (a, σ) ∈ powTrunc M X (N + 1)) :
    (a, σ.smul ((Nat.factorial (N + 1) : ℂ)⁻¹)) ∈ expSubOne M X := by
  have hdegree : N < taylorDegree M X := by
    by_contra hnot
    have hnil := powTrunc_eq_nil_of_degree_le M X hX (N + 1) (by omega)
    rw [hnil] at hσ
    exact List.not_mem_nil hσ
  exact List.mem_flatMap.mpr ⟨N, List.mem_range.mpr hdegree,
    List.mem_map.mpr ⟨(a, σ), hσ, rfl⟩⟩

end Hilbert16.ExponentialMonomial.TaylorSeries
