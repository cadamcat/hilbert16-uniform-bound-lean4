import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundSeedOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SourceOccurrence
import Hilbert16.ExponentialMonomial.Pending.TaylorMinExponentLowerBound
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.FormalRateTranslation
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

/-- Repeated background seeds generate literal terms of the original
band expansion whenever their full extracted exponent is below its cutoff. -/
theorem BandExpansion.expandTerm_repeated_background_seed
    (F : FlagSignature m k) (K : BandChildren m d) (hd : d < m) (T : ℝ)
    (τ : TaylorTerm m d) (hc : τ.coeff ≠ 0)
    (β : ℝ) (ρ : TaylorTerm m (d + 1))
    (hρ : (β, ρ) ∈ factorProduct K τ) (hρc : ρ.coeff ≠ 0)
    (l : Fin m) (hl : τ.background l ≠ 0)
    (a : ℝ) (ha : 0 < a) (hK : a ∈ K.kids l 0)
    (N : ℕ) (hN : β + (N : ℝ) * a + τ.rate ⟨d, hd⟩ < T) :
    ∃ ψ : TaylorTerm m (d + 1), (β + (N : ℝ) * a + τ.rate ⟨d, hd⟩, ψ) ∈ expandTerm F K hd T τ ∧
      ψ.coeff ≠ 0 ∧ ψ.factors.length = ρ.factors.length + N := by
  let Mp := T - τ.rate ⟨d, hd⟩ - min 0 (TaylorSeries.minExponent (factorProduct K τ))
  have hmin : min 0 (TaylorSeries.minExponent (factorProduct K τ)) ≤ β :=
    (min_le_right _ _).trans (TaylorSeries.minExponent_lowerBound _ _ hρ)
  have hNMp : (N : ℝ) * a < Mp := by dsimp [Mp]; linarith
  obtain ⟨σ, hσ, hσc, hσn⟩ := positiveExpansion_repeated_background_seed F K Mp τ l hl a ha hK N hNMp
  obtain ⟨ψ, hψ, hψc, hψn⟩ := expandTerm_occurrence F K hd T τ hc β ((N : ℝ) * a)
    ρ σ hρ hρc hσ hσc hN
  exact ⟨ψ, hψ, hψc, by simpa only [hσn] using hψn⟩

/-- A retained repeated background power pays its raw count through the
original source request. The finite factor witness is taken at the original
child's defining cutoff, with no comparison of evaluated coefficients. -/
theorem retained_background_seed_power_count_le
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hnext : t.band.val + 1 < m)
    (hword : ([] : List (ComplexDerivativeSlot (n + k))) ∈ R.derivatives)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (hc : τ.coeff ≠ 0) (β a : ℝ) (ha : 0 < a) (N : ℕ)
    (hret : β + (N : ℝ) * a + τ.rate t.band < max 0 t.budget + 1)
    (ρ : TaylorTerm m (t.band.val + 1))
    (hρ : (β, ρ) ∈ BandExpansion.factorProduct
      (coreChildren C t.sign t.band.val t.band.isLt
        (BandExpansion.childCutoff (β + (N : ℝ) * a + τ.rate t.band) +
          coreKidShift C t.sign t.band.val t.band.isLt τ)) τ)
    (hρc : ρ.coeff ≠ 0) (l : Fin m) (hl : τ.background l ≠ 0)
    (hK : a ∈ (coreChildren C t.sign t.band.val t.band.isLt
      (BandExpansion.childCutoff (β + (N : ℝ) * a + τ.rate t.band) +
        coreKidShift C t.sign t.band.val t.band.isLt τ)).kids l 0) :
    (ρ.factors.length : ℝ) + (N : ℝ) ≤ displayedRequestConst F C γ
      (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives := by
  let c := β + (N : ℝ) * a + τ.rate t.band
  obtain ⟨ψ, hψ, hψc, hψn⟩ := BandExpansion.expandTerm_repeated_background_seed F _ t.band.isLt
    (BandExpansion.childCutoff c) τ hc β ρ hρ hρc l hl a ha hK N (BandExpansion.lt_childCutoff c)
  have hb := retainedOriginalExpansion_factor_count_le C γ scaleCoeff R t ht hnext hword c hret
    τ hτ ψ hψc hψ
  simpa only [hψn, Nat.cast_add] using hb

end Hilbert16.ExponentialMonomial
