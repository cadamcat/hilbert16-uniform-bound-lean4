import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ActiveRateFactorCount
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundSeedOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepExpansionSupport
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateArgumentStructure
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleProductCoefficients
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundSupport
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinBasic
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # The original root argument for the later rate exponential -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial.BandExpansion

open Hilbert16.Blueprint

variable {m d k : ℕ}

/-- The positive argument occurring in the original later rate exponential. -/
def rootRateArgument (F : FlagSignature m k) (K : BandChildren m d)
    (M : ℝ) (τ : TaylorTerm m d) : TaylorSeries m (d + 1) :=
  (List.finRange m).flatMap fun l =>
    if d < l.val then TaylorSeries.smul (-(τ.rate l : ℂ)) (rateDifference F K M l) else []

/-- The actual root rate exponent has no background powers. -/
def rateOnlyTerm (τ : TaylorTerm m d) : TaylorTerm m d := ⟨1, [], 0, τ.rate⟩

theorem rootRateArgument_positive (F : FlagSignature m k) (K : BandChildren m d)
    (M : ℝ) (τ : TaylorTerm m d) : TaylorSeries.Positive (rootRateArgument F K M τ) := by
  apply TaylorSeries.positive_flatMap
  intro l _
  split_ifs
  · exact TaylorSeries.positive_smul _ (rateDifference_positive F K M l)
  · exact TaylorSeries.positive_nil

theorem rootRateArgument_scaleProducts (F : FlagSignature m k) (K : BandChildren m d)
    (M : ℝ) (τ : TaylorTerm m d) : TaylorSeries.ScaleProducts F (rootRateArgument F K M τ) := by
  intro p hp
  obtain ⟨l, _, hp⟩ := List.mem_flatMap.mp hp
  split_ifs at hp with hl
  · exact ((rateDifference_scaleProducts F K M l hl).smul _) p hp
  · exact False.elim (List.not_mem_nil hp)

theorem rootRateArgument_factorsWithin_deep (F : FlagSignature m k) (K : BandChildren m d)
    (M : ℝ) (τ : TaylorTerm m d) (parents : List (TaylorTerm m d)) :
    TaylorSeries.FactorsWithin (deepChildFactorSet K parents) (rootRateArgument F K M τ) := by
  intro p hp f hf
  obtain ⟨l, _, hp⟩ := List.mem_flatMap.mp hp
  split_ifs at hp with hl
  · exact Finset.mem_union_left _ ((TaylorSeries.factorsWithin_basic _).2.2.1 _ _
      (rateDifference_factorsWithin F K M l) p hp f hf)
  · exact False.elim (List.not_mem_nil hp)

/-- A root exponential occurrence survives all constant background choices. -/
theorem rootRate_exponential_occurrence
    (F : FlagSignature m k) (K : BandChildren m d) (M : ℝ) (τ : TaylorTerm m d)
    (hM : 0 < M) (a : ℝ) (σ : TaylorTerm m (d + 1)) (ha : a < M)
    (hσ : (a, σ) ∈ TaylorSeries.expTrunc M (rootRateArgument F K M τ)) :
    (a, σ) ∈ positiveExpansion F K M τ := by
  apply List.mem_filter.mpr
  refine ⟨?_, by simpa using ha⟩
  simpa only [rootRateArgument, zero_add, TaylorTerm.one_mul] using TaylorSeries.mul_occurrence
    (one_mem_backgrounds K M hM τ (List.finRange m)) hσ

end Hilbert16.ExponentialMonomial.BandExpansion
