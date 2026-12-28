import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ActiveRateFactorCount
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ActiveRateOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.CountedPositiveArgument
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ExponentialPowerOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RootRateArgument
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Retained source counts for the root rate exponential -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial.BandExpansion

open Hilbert16.Blueprint

variable {m d k : ℕ} (F : FlagSignature m k) (K : BandChildren m d) (M : ℝ)
    (τ : TaylorTerm m d) (N0 : ℕ) (hparent : τ.factors.length ≤ N0)
    (hbound : ∀ (a : ℝ) (σ : TaylorTerm m (d + 1)),
      (a, σ) ∈ positiveExpansion F K M τ → σ.coeff ≠ 0 →
      τ.factors.length + σ.factors.length ≤ N0)

include hparent hbound

/-- Every retained root power occurs at its original factorial coefficient
in the root exponential and hence in the whole positive expansion. -/
theorem rootRate_power_factor_count_le (hM : 0 < M)
    (N : ℕ) (p : ℝ × TaylorTerm m (d + 1))
    (hp : p ∈ TaylorSeries.powTrunc M (rootRateArgument F K M τ) N) (hc : p.2.coeff ≠ 0) :
    τ.factors.length + p.2.factors.length ≤ N0 := by
  obtain ⟨a, σ⟩ := p
  cases N with
  | zero =>
      have hs : σ = TaylorTerm.one := congrArg Prod.snd (List.mem_singleton.mp hp)
      rw [hs]
      simpa [TaylorTerm.one] using hparent
  | succ N =>
      let c : ℂ := (Nat.factorial (N + 1) : ℂ)⁻¹
      have he := TaylorSeries.powTrunc_occurs_expSubOne _ (rootRateArgument_positive F K M τ)
        M N a σ hp
      have ha : a < M := of_decide_eq_true (List.mem_filter.mp hp).2
      have hσ := rootRate_exponential_occurrence F K M τ hM a (σ.smul c) ha
        (List.mem_append_right _ he)
      have hσc : (σ.smul c).coeff ≠ 0 :=
        mul_ne_zero (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (N + 1))) hc
      exact hbound a (σ.smul c) hσ hσc

omit hparent in
/-- Nonzero root seeds come only from nonzero parent rates, so all their
raw factors are already counted by a contributing rate occurrence. -/
theorem rootRate_argument_seed_count_le
    (p : ℝ × TaylorTerm m (d + 1)) (hp : p ∈ rootRateArgument F K M τ) (hc : p.2.coeff ≠ 0) :
    τ.factors.length + p.2.factors.length ≤ N0 := by
  obtain ⟨l, _, hp⟩ := List.mem_flatMap.mp hp
  split_ifs at hp with hl
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hcoeff : (-(τ.rate l : ℂ)) ≠ 0 := (mul_ne_zero_iff.mp hc).1
    have hreal : τ.rate l ≠ 0 := by exact_mod_cast neg_ne_zero.mp hcoeff
    have hqc : q.2.coeff ≠ 0 := (mul_ne_zero_iff.mp hc).2
    exact activeRate_factor_count_le F K M τ N0 hbound l (ActiveRate.root l hl hreal) q.1 q.2 hq hqc
  · exact False.elim (List.not_mem_nil hp)

/-- Original root power boundaries retain the same reserved parent cost
as the internal dependent rate boundaries. -/
theorem rootRate_boundary_factor_count_le (hM : 0 < M)
    (N : ℕ) (p : ℝ × TaylorTerm m (d + 1))
    (hp : p ∈ TaylorSeries.mul (TaylorSeries.powTrunc M (rootRateArgument F K M τ) N)
      (rootRateArgument F K M τ)) (hc : p.2.coeff ≠ 0) :
    τ.factors.length + p.2.factors.length ≤ 2 * N0 + 1 := by
  apply TaylorSeries.power_boundary_factor_count_of_prefix _ M τ.factors.length N0
    (rootRate_power_factor_count_le F K M τ N0 hparent hbound hM) ?_ N p hp hc
  intro q hq hqc
  exact Nat.le_trans (rootRate_argument_seed_count_le F K M τ N0 hbound q hq hqc) (Nat.le_succ N0)

/-- Larger cutoffs force strict exponent spare in every nonzero root
argument term, allowing all its requested jets to be uniformly bounded. -/
theorem rootRate_argument_factor_cost_lt
    (eta : ℝ) (heta : 0 < eta)
    (hM : (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta < M)
    (p : ℝ × TaylorTerm m (d + 1)) (hp : p ∈ rootRateArgument F K M τ) (hc : p.2.coeff ≠ 0) :
    (p.2.factors.length : ℝ) * eta < p.1 := by
  have hcost : 0 ≤ (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta := by
    have hp : (τ.factors.length : ℝ) ≤ (N0 : ℝ) := Nat.cast_le.mpr hparent
    apply mul_nonneg _ heta.le
    linarith [show (0 : ℝ) ≤ (N0 : ℝ) from Nat.cast_nonneg N0]
  apply TaylorSeries.factor_cost_lt_of_retained_powers _ (rootRateArgument_positive F K M τ)
    M τ.factors.length N0 hparent
    (rootRate_power_factor_count_le F K M τ N0 hparent hbound (hcost.trans_lt hM)) ?_ eta heta hM p hp hc
  intro q hq hqc
  exact Nat.le_trans (rootRate_argument_seed_count_le F K M τ N0 hbound q hq hqc) (Nat.le_succ N0)

end Hilbert16.ExponentialMonomial.BandExpansion
