import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ActiveRateFactorCount
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ActiveRateOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveSeedOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateArgumentOccurrence
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Positive exponent spare for a contributing rate argument -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial.BandExpansion

open Hilbert16.Blueprint

variable {m d k : ℕ}

/-- Beyond the paid boundary loss, every nonzero argument coefficient has
strictly more positive exponent than its raw factor cost. Otherwise a
retained repetition would exceed the original positive source count. -/
theorem activeRate_argument_factor_cost_lt
    (F : FlagSignature m k) (K : BandChildren m d) (M : ℝ) (τ : TaylorTerm m d)
    (N0 : ℕ) (hparent : τ.factors.length ≤ N0)
    (hbound : ∀ (a : ℝ) (σ : TaylorTerm m (d + 1)),
      (a, σ) ∈ positiveExpansion F K M τ → σ.coeff ≠ 0 →
      τ.factors.length + σ.factors.length ≤ N0)
    (l : Fin m) (hl : ActiveRate F τ l) (hfree : l ∉ Set.range F.freeNode)
    (eta : ℝ) (heta : 0 < eta)
    (hM : (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta < M)
    (a : ℝ) (σ : TaylorTerm m (d + 1))
    (hσ : (a, σ) ∈ rateArgument F K M l) (hσc : σ.coeff ≠ 0) :
    (σ.factors.length : ℝ) * eta < a := by
  have ha : 0 < a := rateArgument_positive F K M l (a, σ) hσ
  by_cases hzero : σ.factors.length = 0
  · simpa only [hzero, Nat.cast_zero, zero_mul] using ha
  let nf := σ.factors.length
  let T := N0 - τ.factors.length
  let r := T / nf + 1
  have hnf : 0 < nf := by dsimp [nf]; omega
  have hmod : T % nf < nf := Nat.mod_lt T hnf
  have hdiv : T / nf * nf + T % nf = T := by
    simpa only [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div T nf
  have hlow : T < r * nf := by
    dsimp only [r]
    rw [add_mul, one_mul]
    omega
  have hupp : r * nf ≤ T + nf := by
    dsimp only [r]
    rw [add_mul, one_mul]
    omega
  have hseed := activeRate_argument_seed_count_le F K M τ N0 hbound hparent l hl hfree a σ hσ hσc
  have htotal : τ.factors.length + r * nf ≤ 2 * N0 + 1 := by
    dsimp [T, nf] at hupp ⊢
    omega
  by_contra hnot
  have haCost : a ≤ (nf : ℝ) * eta := le_of_not_gt hnot
  have hrCount : (r : ℝ) * (nf : ℝ) ≤ 2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ) := by
    have hc : (τ.factors.length : ℝ) + (r : ℝ) * (nf : ℝ) ≤ 2 * (N0 : ℝ) + 1 := by
      exact_mod_cast htotal
    linarith
  have hrM : (r : ℝ) * a < M := by
    calc
      _ ≤ ((r : ℝ) * (nf : ℝ)) * eta := by
        have hh := mul_le_mul_of_nonneg_left haCost (Nat.cast_nonneg r)
        simpa only [mul_assoc] using hh
      _ ≤ (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta :=
        mul_le_mul_of_nonneg_right hrCount heta.le
      _ < M := hM
  obtain ⟨ρ, hρ, hρc, hρn⟩ := TaylorSeries.powTrunc_repeated_seed
    (rateArgument F K M l) M a σ ha hσ hσc r hrM
  have hpaid := activeRate_power_factor_count_le F K M τ N0 hbound hparent l hl hfree
    r ((r : ℝ) * a) ρ hρ hρc
  rw [hρn] at hpaid
  dsimp [T, nf] at hlow
  omega

end Hilbert16.ExponentialMonomial.BandExpansion
