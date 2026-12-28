import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepFactorMinimum
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalPositiveSupport
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinBasic
import Hilbert16.ExponentialMonomial.Pending.TaylorMinExponentLowerBound
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueMul
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
/-! # Finite extracted term factors and nonpositive adjusted cutoffs -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d k : ℕ}

/-- The finite atlas product with its extracted weight and ordinary base. -/
def BandExpansion.factorTermSeries (K : BandChildren m d) (hd : d < m) (τ : TaylorTerm m d) :
    TaylorSeries m (d + 1) :=
  TaylorSeries.shift (τ.rate ⟨d, hd⟩)
    (TaylorSeries.mul [(0, baseTerm τ)] (factorProduct K τ))

theorem BandExpansion.factorTermSeries_value (K : BandChildren m d) (hd : d < m)
    (τ : TaylorTerm m d) (v : TermValuation m (d + 1)) (Z : ℂ) :
    TaylorSeries.value v Z (factorTermSeries K hd τ) =
      (TaylorSeries.weight Z (τ.rate ⟨d, hd⟩) * (baseTerm τ).value v) *
        TaylorSeries.value v Z (factorProduct K τ) := by
  rw [factorTermSeries, TaylorSeries.value_shift_local, TaylorSeries.value_mul]
  simp [TaylorSeries.value, TaylorSeries.weight, mul_assoc]

theorem BandExpansion.factorTermSeries_lowerBound (K : BandChildren m d) (hd : d < m)
    (τ : TaylorTerm m d) :
    TaylorSeries.LowerBound
      (τ.rate ⟨d, hd⟩ + min 0 (TaylorSeries.minExponent (factorProduct K τ))) (factorTermSeries K hd τ) := by
  have hbase : TaylorSeries.LowerBound 0 ([(0, baseTerm τ)] : TaylorSeries m (d + 1)) := by
    intro p hp; obtain rfl := List.mem_singleton.mp hp; exact le_rfl
  have hf := (TaylorSeries.minExponent_lowerBound (factorProduct K τ)).mono (min_le_right 0 _)
  simpa only [factorTermSeries, zero_add, add_comm] using TaylorSeries.lowerBound_shift (τ.rate ⟨d, hd⟩)
    (TaylorSeries.lowerBound_mul hbase hf)

theorem BandExpansion.factorTermSeries_factorsWithin_deep (K : BandChildren m d)
    (terms : List (TaylorTerm m d)) (hd : d < m) (τ : TaylorTerm m d) (hτ : τ ∈ terms) :
    TaylorSeries.FactorsWithin (deepChildFactorSet K terms) (factorTermSeries K hd τ) := by
  apply (TaylorSeries.factorsWithin_basic _).2.2.2.2.2.1
  apply (TaylorSeries.factorsWithin_basic _).2.2.2.1
  · apply (TaylorSeries.factorsWithin_basic _).2.2.2.2.2.2 _ _
    intro f hf; simp [baseTerm] at hf
  · exact factorProduct_factorsWithin_deep K terms τ hτ

theorem BandExpansion.fullTermSeries_value (F : FlagSignature m k) (K : BandChildren m d)
    (hd : d < m) (M : ℝ) (τ : TaylorTerm m d) (v : TermValuation m (d + 1)) (Z : ℂ) :
    TaylorSeries.value v Z (fullTermSeries F K hd M τ) =
      TaylorSeries.value v Z (factorTermSeries K hd τ) *
        TaylorSeries.value v Z (positiveExpansion F K
          (M - τ.rate ⟨d, hd⟩ - min 0 (TaylorSeries.minExponent (factorProduct K τ))) τ) := by
  rw [fullTermSeries, TaylorSeries.value_shift_local, TaylorSeries.value_mul, TaylorSeries.value_mul,
    factorTermSeries_value]
  simp [TaylorSeries.value, TaylorSeries.weight, mul_assoc]

/-- At a nonpositive cutoff the outer truncation removes the entire
nonnegative terminal background product, including its constant. -/
theorem BandExpansion.positiveExpansion_eq_nil_terminal_of_nonpos (F : FlagSignature m k)
    (K : BandChildren m d) (hm : d + 1 = m) (M : ℝ) (hM : M ≤ 0) (τ : TaylorTerm m d) :
    positiveExpansion F K M τ = [] := by
  have hl : ∀ l : Fin m, ¬d < l.val := fun l => by have := l.isLt; omega
  have hnil : ((List.finRange m).flatMap fun l =>
      if d < l.val then TaylorSeries.smul (-(τ.rate l : ℂ)) (rateDifference F K M l) else []) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro l _; exact ite_eq_right (hl l)
  rw [positiveExpansion, hnil, TaylorSeries.expTrunc_nil, TaylorSeries.mulTrunc, TaylorSeries.mul_one_right]
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  simpa only [decide_eq_true_eq] using not_lt_of_ge (hM.trans (backgrounds_lowerBound K M τ _ p hp))

theorem BandExpansion.fullTermSeries_eq_nil_terminal_of_nonpos (F : FlagSignature m k)
    (K : BandChildren m d) (hd : d < m) (hm : d + 1 = m) (M : ℝ) (τ : TaylorTerm m d)
    (hM : M - τ.rate ⟨d, hd⟩ - min 0 (TaylorSeries.minExponent (factorProduct K τ)) ≤ 0) :
    fullTermSeries F K hd M τ = [] := by
  dsimp only [fullTermSeries]
  rw [positiveExpansion_eq_nil_terminal_of_nonpos F K hm _ hM τ]
  simp [TaylorSeries.mul, TaylorSeries.shift]

end Hilbert16.ExponentialMonomial
