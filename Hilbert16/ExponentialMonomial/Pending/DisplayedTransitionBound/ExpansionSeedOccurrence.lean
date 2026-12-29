import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.ExponentialMonomial.Pending.TaylorMinExponentLowerBound
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SourceOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundSeedOccurrence
/-! # Repeated seed occurrences in original displayed source children -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {m d k : ℕ}

/-- Multiplying a finite factor occurrence and a positive expansion
occurrence by the original base term preserves both counts and nonvanishing. -/
theorem BandExpansion.expandTerm_occurrence
    (F : FlagSignature m k) (K : BandChildren m d) (hd : d < m) (T : ℝ)
    (τ : TaylorTerm m d) (hc : τ.coeff ≠ 0)
    (β a : ℝ) (ρ σ : TaylorTerm m (d + 1))
    (hρ : (β, ρ) ∈ factorProduct K τ) (hρc : ρ.coeff ≠ 0)
    (hσ : (a, σ) ∈ positiveExpansion F K
      (T - τ.rate ⟨d, hd⟩ - min 0 (TaylorSeries.minExponent (factorProduct K τ))) τ)
    (hσc : σ.coeff ≠ 0) (hT : β + a + τ.rate ⟨d, hd⟩ < T) :
    ∃ ψ : TaylorTerm m (d + 1), (β + a + τ.rate ⟨d, hd⟩, ψ) ∈ expandTerm F K hd T τ ∧
      ψ.coeff ≠ 0 ∧ ψ.factors.length = ρ.factors.length + σ.factors.length := by
  refine ⟨(baseTerm τ).mul (ρ.mul σ), ?_, ?_, ?_⟩
  · change _ ∈ TaylorSeries.truncate T (TaylorSeries.shift (τ.rate ⟨d, hd⟩)
      (TaylorSeries.mul [(0, baseTerm τ)]
        (TaylorSeries.mul (factorProduct K τ) (positiveExpansion F K
          (T - τ.rate ⟨d, hd⟩ - min 0 (TaylorSeries.minExponent (factorProduct K τ))) τ))))
    apply List.mem_filter.mpr
    refine ⟨?_, by simpa using hT⟩
    apply List.mem_map.mpr
    refine ⟨(β + a, (baseTerm τ).mul (ρ.mul σ)), ?_, rfl⟩
    simpa only [zero_add] using TaylorSeries.mul_occurrence
      (List.mem_singleton_self (0, baseTerm τ)) (TaylorSeries.mul_occurrence hρ hσ)
  · exact mul_ne_zero hc (mul_ne_zero hρc hσc)
  · simp [TaylorTerm.mul, baseTerm]

end Hilbert16.ExponentialMonomial
