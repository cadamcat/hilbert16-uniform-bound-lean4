import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundSeedOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ExponentialPowerOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateArgumentOccurrence
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Nonzero rate ancestry in a positive band expansion -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial.BandExpansion

open Hilbert16.Blueprint

variable {m d k : ℕ}

/-- A later rate reached from a nonzero parent rate through nonfree nodes
and nonzero flag coefficients. -/
inductive ActiveRate (F : FlagSignature m k) (τ : TaylorTerm m d) : Fin m → Prop
  | root (l : Fin m) (hl : d < l.val) (hc : τ.rate l ≠ 0) : ActiveRate F τ l
  | later {l q : Fin m} (hl : ActiveRate F τ l) (hfree : l ∉ Set.range F.freeNode)
      (hlq : l < q) (hc : F.coefficient l q ≠ 0) : ActiveRate F τ q

theorem ActiveRate.later_than_band {F : FlagSignature m k} {τ : TaylorTerm m d}
    {l : Fin m} (hl : ActiveRate F τ l) : d < l.val := by
  induction hl with
  | root l hl _ => exact hl
  | @later l q _ _ hlq _ ih => exact lt_trans ih hlq

/-- A nonzero root rate occurrence survives its scalar multiplier and the
constant terms of every background factor. -/
theorem positiveExpansion_root_rate_occurrence
    (F : FlagSignature m k) (K : BandChildren m d) (M : ℝ) (τ : TaylorTerm m d)
    (l : Fin m) (hl : d < l.val) (hc : τ.rate l ≠ 0)
    (a : ℝ) (σ : TaylorTerm m (d + 1))
    (hσ : (a, σ) ∈ rateDifference F K M l) (hσc : σ.coeff ≠ 0) :
    ∃ ψ : TaylorTerm m (d + 1), (a, ψ) ∈ positiveExpansion F K M τ ∧
      ψ.coeff ≠ 0 ∧ ψ.factors.length = σ.factors.length := by
  have ha : a < M := rateDifference_occurrence_lt F K M l a σ hσ
  have hM : 0 < M := (rateDifference_positive F K M l (a, σ) hσ).trans ha
  let c : ℂ := -(τ.rate l : ℂ)
  let ρ := σ.smul c
  have hρ : (a, ρ) ∈ (List.finRange m).flatMap (fun q =>
      if d < q.val then TaylorSeries.smul (-(τ.rate q : ℂ)) (rateDifference F K M q) else []) := by
    apply List.mem_flatMap.mpr
    refine ⟨l, by simp, ?_⟩
    simp only [ite_eq_left hl]
    exact List.mem_map.mpr ⟨(a, σ), hσ, rfl⟩
  have hexp := TaylorSeries.expTrunc_linear_occurrence _ M a ρ ha hρ
  refine ⟨ρ, ?_, ?_, rfl⟩
  · apply List.mem_filter.mpr
    refine ⟨?_, by simpa using ha⟩
    simpa only [zero_add, TaylorTerm.one_mul] using TaylorSeries.mul_occurrence
      (one_mem_backgrounds K M hM τ (List.finRange m)) hexp
  · exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hc)) hσc

/-- Every retained nonzero rate coefficient on an active ancestry path
occurs in the full positive expansion with the same exponent and raw count. -/
theorem positiveExpansion_active_rate_occurrence
    (F : FlagSignature m k) (K : BandChildren m d) (M : ℝ) (τ : TaylorTerm m d)
    (l : Fin m) (hl : ActiveRate F τ l) (a : ℝ) (σ : TaylorTerm m (d + 1))
    (hσ : (a, σ) ∈ rateDifference F K M l) (hσc : σ.coeff ≠ 0) :
    ∃ ψ : TaylorTerm m (d + 1), (a, ψ) ∈ positiveExpansion F K M τ ∧
      ψ.coeff ≠ 0 ∧ ψ.factors.length = σ.factors.length := by
  induction hl generalizing a σ with
  | root l hl hc => exact positiveExpansion_root_rate_occurrence F K M τ l hl hc a σ hσ hσc
  | @later l q hl hfree hlq hc ih =>
      let ρ := (dependentScale F l).mul (σ.smul (F.coefficient l q : ℂ))
      have hρ : (a, ρ) ∈ rateDifference F K M l :=
        rateDifference_argument_occurrence F K M l hfree a _
          (rateDifference_occurrence_lt F K M q a σ hσ)
          (rateArgument_later_occurrence F K M l q hlq a σ hσ)
      have hρc : ρ.coeff ≠ 0 := by
        dsimp [ρ, TaylorTerm.mul, dependentScale, TaylorTerm.smul]
        exact mul_ne_zero one_ne_zero (mul_ne_zero (by exact_mod_cast hc) hσc)
      obtain ⟨ψ, hψ, hψc, hψn⟩ := ih a ρ hρ hρc
      exact ⟨ψ, hψ, hψc, by simpa [ρ, TaylorTerm.mul, dependentScale, TaylorTerm.smul] using hψn⟩

end Hilbert16.ExponentialMonomial.BandExpansion
