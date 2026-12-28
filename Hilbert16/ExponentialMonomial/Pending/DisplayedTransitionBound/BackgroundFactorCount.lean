import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundSeedOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.CountedPositiveArgument
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ExponentialPowerOccurrence
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Retained source counts for scalar background exponentials -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial.BandExpansion

open Hilbert16.Blueprint

variable {m d k : ℕ}

/-- A scalar background exponential occurrence survives all other
background factors and the root rate factor at their constant terms. -/
theorem background_exponential_occurrence
    (F : FlagSignature m k) (K : BandChildren m d) (M : ℝ) (τ : TaylorTerm m d)
    (l : Fin m) (hl : τ.background l ≠ 0) (hM : 0 < M)
    (a : ℝ) (σ : TaylorTerm m (d + 1)) (ha : a < M)
    (hσ : (a, σ) ∈ TaylorSeries.expTrunc M
      (TaylorSeries.smul (τ.background l : ℂ) (backgroundIncrement K l))) :
    (a, σ) ∈ positiveExpansion F K M τ := by
  have hf : (a, σ) ∈ backgroundFactor K M τ l := by
    simpa only [backgroundFactor, if_neg hl] using hσ
  have hb := backgroundFactor_mem_backgrounds K M τ l (List.finRange m)
    (List.mem_finRange l) a σ ha hf hM
  apply List.mem_filter.mpr
  refine ⟨?_, by simpa using ha⟩
  simpa only [add_zero, TaylorTerm.mul_one] using
    TaylorSeries.mul_occurrence hb (TaylorSeries.one_mem_expTrunc _ _)

variable (F : FlagSignature m k) (K : BandChildren m d) (M : ℝ)
    (τ : TaylorTerm m d) (N0 : ℕ) (hparent : τ.factors.length ≤ N0)
    (hbound : ∀ (a : ℝ) (σ : TaylorTerm m (d + 1)),
      (a, σ) ∈ positiveExpansion F K M τ → σ.coeff ≠ 0 →
      τ.factors.length + σ.factors.length ≤ N0)

include hparent hbound

/-- The retained powers of an actual nonzero background coefficient use
the same source count as the entire positive expansion. -/
theorem background_power_factor_count_le (l : Fin m) (hl : τ.background l ≠ 0)
    (hM : 0 < M) (N : ℕ) (p : ℝ × TaylorTerm m (d + 1))
    (hp : p ∈ TaylorSeries.powTrunc M
      (TaylorSeries.smul (τ.background l : ℂ) (backgroundIncrement K l)) N)
    (hc : p.2.coeff ≠ 0) : τ.factors.length + p.2.factors.length ≤ N0 := by
  obtain ⟨a, σ⟩ := p
  cases N with
  | zero =>
      have hs : σ = TaylorTerm.one := congrArg Prod.snd (List.mem_singleton.mp hp)
      rw [hs]
      simpa [TaylorTerm.one] using hparent
  | succ N =>
      let c : ℂ := (Nat.factorial (N + 1) : ℂ)⁻¹
      have he := TaylorSeries.powTrunc_occurs_expSubOne _
        (TaylorSeries.positive_smul _ (backgroundIncrement_positive K l)) M N a σ hp
      have ha : a < M := of_decide_eq_true (List.mem_filter.mp hp).2
      have hσ := background_exponential_occurrence F K M τ l hl hM a (σ.smul c) ha
        (List.mem_append_right _ he)
      have hσc : (σ.smul c).coeff ≠ 0 :=
        mul_ne_zero (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (N + 1))) hc
      exact hbound a (σ.smul c) hσ hσc

omit hparent hbound in
/-- Each scalar increment seed contains exactly one raw atlas factor. -/
theorem background_argument_seed_factor_count (l : Fin m) (c : ℂ)
    (p : ℝ × TaylorTerm m (d + 1))
    (hp : p ∈ TaylorSeries.smul c (backgroundIncrement K l)) : p.2.factors.length = 1 := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
  simp [TaylorTerm.smul, TaylorTerm.factor]

/-- All scalar power boundaries retain the parent allowance and use at
most twice the original positive source count plus one. -/
theorem background_boundary_factor_count_le (l : Fin m) (hl : τ.background l ≠ 0)
    (hM : 0 < M) (N : ℕ) (p : ℝ × TaylorTerm m (d + 1))
    (hp : p ∈ TaylorSeries.mul (TaylorSeries.powTrunc M
      (TaylorSeries.smul (τ.background l : ℂ) (backgroundIncrement K l)) N)
      (TaylorSeries.smul (τ.background l : ℂ) (backgroundIncrement K l)))
    (hc : p.2.coeff ≠ 0) : τ.factors.length + p.2.factors.length ≤ 2 * N0 + 1 := by
  apply TaylorSeries.power_boundary_factor_count_of_prefix _ M τ.factors.length N0
    (background_power_factor_count_le F K M τ N0 hparent hbound l hl hM) ?_ N p hp hc
  intro q hq _
  rw [background_argument_seed_factor_count K l (τ.background l : ℂ) q hq]
  omega

/-- Above the paid cutoff loss, every nonzero scalar seed has strictly
more exponent than its raw factor cost. -/
theorem background_argument_factor_cost_lt (l : Fin m) (hl : τ.background l ≠ 0)
    (eta : ℝ) (heta : 0 < eta)
    (hM : (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta < M)
    (p : ℝ × TaylorTerm m (d + 1))
    (hp : p ∈ TaylorSeries.smul (τ.background l : ℂ) (backgroundIncrement K l))
    (hc : p.2.coeff ≠ 0) : (p.2.factors.length : ℝ) * eta < p.1 := by
  have hcost : 0 ≤ (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta := by
    have hp : (τ.factors.length : ℝ) ≤ (N0 : ℝ) := Nat.cast_le.mpr hparent
    apply mul_nonneg _ heta.le
    linarith [show (0 : ℝ) ≤ (N0 : ℝ) from Nat.cast_nonneg N0]
  apply TaylorSeries.factor_cost_lt_of_retained_powers _
    (TaylorSeries.positive_smul _ (backgroundIncrement_positive K l)) M τ.factors.length N0 hparent
    (background_power_factor_count_le F K M τ N0 hparent hbound l hl (hcost.trans_lt hM))
    ?_ eta heta hM p hp hc
  intro q hq _
  rw [background_argument_seed_factor_count K l (τ.background l : ℂ) q hq]
  omega

end Hilbert16.ExponentialMonomial.BandExpansion
