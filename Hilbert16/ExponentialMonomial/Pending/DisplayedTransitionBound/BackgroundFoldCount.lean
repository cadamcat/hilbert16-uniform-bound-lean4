import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundFoldOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundSeedOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RootRateArgument
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundSupport
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Source counts for the original background multiplication boundaries -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial.BandExpansion

open Hilbert16.Blueprint

variable {m d k : ℕ} (F : FlagSignature m k) (K : BandChildren m d) (M : ℝ)
    (τ : TaylorTerm m d) (N0 : ℕ)
    (hbound : ∀ (a : ℝ) (σ : TaylorTerm m (d + 1)),
      (a, σ) ∈ positiveExpansion F K M τ → σ.coeff ≠ 0 →
      τ.factors.length + σ.factors.length ≤ N0)

include hbound

/-- All nonzero terms of a retained suffix have their raw factor cost
counted by the same original positive expansion. -/
theorem backgroundProduct_suffix_factor_count_le (hM : 0 < M)
    (pre ls : List (Fin m)) (hsplit : List.finRange m = pre ++ ls)
    (p : ℝ × TaylorTerm m (d + 1)) (hp : p ∈ backgroundProduct K M τ ls)
    (hc : p.2.coeff ≠ 0) : τ.factors.length + p.2.factors.length ≤ N0 := by
  exact hbound p.1 p.2 (backgroundProduct_suffix_occurrence F K M τ pre ls hsplit p.1 p.2
    (backgroundProduct_mem_lt K M τ hM ls p hp) hp) hc

/-- The individual background factors have the same retained count. -/
theorem backgroundFactor_factor_count_le (hM : 0 < M) (l : Fin m)
    (p : ℝ × TaylorTerm m (d + 1)) (hp : p ∈ backgroundFactor K M τ l)
    (hc : p.2.coeff ≠ 0) : τ.factors.length + p.2.factors.length ≤ N0 := by
  have ha := backgroundFactor_mem_lt K M τ hM l p hp
  apply hbound p.1 p.2 ?_ hc
  apply backgroundProduct_occurrence F K M τ p.1 p.2 ha
  exact backgroundFactor_mem_backgrounds K M τ l (List.finRange m) (List.mem_finRange l)
    p.1 p.2 ha hp hM

/-- Before each original background multiplication is truncated, its
nonzero terms cost at most two retained counts, with the parent reserved. -/
theorem backgroundProduct_boundary_factor_count_le (hM : 0 < M)
    (pre : List (Fin m)) (l : Fin m) (ls : List (Fin m))
    (hsplit : List.finRange m = pre ++ l :: ls)
    (p : ℝ × TaylorTerm m (d + 1))
    (hp : p ∈ TaylorSeries.mul (backgroundFactor K M τ l) (backgroundProduct K M τ ls))
    (hc : p.2.coeff ≠ 0) : τ.factors.length + p.2.factors.length ≤ 2 * N0 + 1 := by
  obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  have hqc := (mul_ne_zero_iff.mp hc).1
  have hrc := (mul_ne_zero_iff.mp hc).2
  have hqcount := backgroundFactor_factor_count_le F K M τ N0 hbound hM l q hq hqc
  have hsplit' : List.finRange m = (pre ++ [l]) ++ ls := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hsplit
  have hrcount := backgroundProduct_suffix_factor_count_le F K M τ N0 hbound hM
    (pre ++ [l]) ls hsplit' r hr hrc
  simp only [TaylorTerm.mul, List.length_append]
  omega

/-- The last background times root multiplication uses the same two
retained counts as the inner background boundaries. -/
theorem positiveExpansion_boundary_factor_count_le (hM : 0 < M)
    (p : ℝ × TaylorTerm m (d + 1))
    (hp : p ∈ TaylorSeries.mul (backgroundProduct K M τ (List.finRange m))
      (TaylorSeries.expTrunc M (rootRateArgument F K M τ)))
    (hc : p.2.coeff ≠ 0) : τ.factors.length + p.2.factors.length ≤ 2 * N0 + 1 := by
  obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  have hqc := (mul_ne_zero_iff.mp hc).1
  have hrc := (mul_ne_zero_iff.mp hc).2
  have hqcount := backgroundProduct_suffix_factor_count_le F K M τ N0 hbound hM
    [] (List.finRange m) rfl q hq hqc
  have hr' := hr
  rw [← TaylorSeries.truncate_expTrunc_of_pos M hM _] at hr'
  have ha : r.1 < M := of_decide_eq_true (List.mem_filter.mp hr').2
  have hrcount := hbound r.1 r.2 (rootRate_exponential_occurrence F K M τ hM r.1 r.2 ha hr) hrc
  simp only [TaylorTerm.mul, List.length_append]
  omega

end Hilbert16.ExponentialMonomial.BandExpansion
