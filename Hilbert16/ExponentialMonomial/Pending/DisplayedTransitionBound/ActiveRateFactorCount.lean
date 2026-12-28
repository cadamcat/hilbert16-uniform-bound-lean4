import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ActiveRateOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ExponentialPowerOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateArgumentOccurrence
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Raw-factor counts of contributing rate multiplication boundaries -/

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

/-- A contributing rate inherits its nonzero coefficient count from the
complete positive expansion. -/
theorem activeRate_factor_count_le (l : Fin m) (hl : ActiveRate F τ l)
    (a : ℝ) (σ : TaylorTerm m (d + 1))
    (hσ : (a, σ) ∈ rateDifference F K M l) (hσc : σ.coeff ≠ 0) :
    τ.factors.length + σ.factors.length ≤ N0 := by
  obtain ⟨ψ, hψ, hψc, hψn⟩ := positiveExpansion_active_rate_occurrence F K M τ l hl a σ hσ hσc
  simpa only [hψn] using hbound a ψ hψ hψc

/-- A retained internal power prefix contributes at its original factorial
coefficient to its rate node. The zero-th power has no raw factors. -/
theorem activeRate_power_factor_count_le (hparent : τ.factors.length ≤ N0)
    (l : Fin m) (hl : ActiveRate F τ l) (hfree : l ∉ Set.range F.freeNode)
    (N : ℕ) (a : ℝ) (σ : TaylorTerm m (d + 1))
    (hσ : (a, σ) ∈ TaylorSeries.powTrunc M (rateArgument F K M l) N) (hσc : σ.coeff ≠ 0) :
    τ.factors.length + σ.factors.length ≤ N0 := by
  cases N with
  | zero =>
      have hs : σ = TaylorTerm.one := congrArg Prod.snd (List.mem_singleton.mp hσ)
      rw [hs]
      simpa [TaylorTerm.one] using hparent
  | succ N =>
      let c : ℂ := (Nat.factorial (N + 1) : ℂ)⁻¹
      let ρ := (dependentScale F l).mul (σ.smul c)
      have ha : a < M := of_decide_eq_true (List.mem_filter.mp hσ).2
      have hρ : (a, ρ) ∈ rateDifference F K M l :=
        rateDifference_exponential_occurrence F K M l hfree a _ ha
          (TaylorSeries.powTrunc_occurs_expSubOne _ (rateArgument_positive F K M l) M N a σ hσ)
      have hρc : ρ.coeff ≠ 0 := by
        dsimp [ρ, c, dependentScale, TaylorTerm.mul, TaylorTerm.smul]
        exact mul_ne_zero one_ne_zero
          (mul_ne_zero (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (N + 1))) hσc)
      have hb := activeRate_factor_count_le F K M τ N0 hbound l hl a ρ hρ hρc
      simpa [ρ, dependentScale, TaylorTerm.mul, TaylorTerm.smul] using hb

/-- A nonzero extra argument seed is either a contributing later rate term,
or one background raw. Zero flag scalar branches cannot supply such a seed. -/
theorem activeRate_argument_seed_count_le (hparent : τ.factors.length ≤ N0)
    (l : Fin m) (hl : ActiveRate F τ l) (hfree : l ∉ Set.range F.freeNode)
    (a : ℝ) (σ : TaylorTerm m (d + 1))
    (hσ : (a, σ) ∈ rateArgument F K M l) (hσc : σ.coeff ≠ 0) :
    τ.factors.length + σ.factors.length ≤ N0 + 1 := by
  rcases List.mem_append.mp hσ with hσ | hσ
  · obtain ⟨q, _, hσ⟩ := List.mem_flatMap.mp hσ
    split_ifs at hσ with hlq
    · obtain ⟨p, hp, he⟩ := List.mem_map.mp hσ
      obtain ⟨a', ρ⟩ := p
      cases he
      have hcoeff : (F.coefficient l q.1 : ℂ) ≠ 0 := (mul_ne_zero_iff.mp hσc).1
      have hreal : F.coefficient l q.1 ≠ 0 := by exact_mod_cast hcoeff
      have hρc : ρ.coeff ≠ 0 := (mul_ne_zero_iff.mp hσc).2
      have hb := activeRate_factor_count_le F K M τ N0 hbound q.1
        (ActiveRate.later hl hfree hlq hreal) a' ρ hp hρc
      simpa only [TaylorTerm.smul] using Nat.le_trans hb (Nat.le_succ N0)
    · exact False.elim (List.not_mem_nil hσ)
  · obtain ⟨a', ha', he⟩ := List.mem_map.mp hσ
    cases he
    simpa [TaylorTerm.factor] using Nat.add_le_add_right hparent 1

/-- Every nonzero internal multiplication boundary uses at most two
retained source counts and one extra raw seed, including the parent factors. -/
theorem activeRate_boundary_factor_count_le (hparent : τ.factors.length ≤ N0)
    (l : Fin m) (hl : ActiveRate F τ l) (hfree : l ∉ Set.range F.freeNode)
    (N : ℕ) (p : ℝ × TaylorTerm m (d + 1))
    (hp : p ∈ TaylorSeries.mul (TaylorSeries.powTrunc M (rateArgument F K M l) N)
      (rateArgument F K M l)) (hpc : p.2.coeff ≠ 0) :
    τ.factors.length + p.2.factors.length ≤ 2 * N0 + 1 := by
  obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
  have hqc : q.2.coeff ≠ 0 := (mul_ne_zero_iff.mp hpc).1
  have hsc : s.2.coeff ≠ 0 := (mul_ne_zero_iff.mp hpc).2
  have hqbound := activeRate_power_factor_count_le F K M τ N0 hbound hparent l hl hfree N q.1 q.2 hq hqc
  have hsbound := activeRate_argument_seed_count_le F K M τ N0 hbound hparent l hl hfree s.1 s.2 hs hsc
  simp only [TaylorTerm.mul, List.length_append]
  omega

end Hilbert16.ExponentialMonomial.BandExpansion
