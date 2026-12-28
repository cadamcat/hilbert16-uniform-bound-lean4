import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundFoldOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundProductStructure
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RootRateArgument
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SeriesRepetition
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Repetition in the original complete positive expansion -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d k : ℕ}

/-- Nonnegative exponents leave no term below a nonpositive cutoff. -/
theorem TaylorSeries.truncate_eq_nil_of_lowerBound_nonneg (P : TaylorSeries m d)
    (hP : TaylorSeries.LowerBound 0 P) (M : ℝ) (hM : M ≤ 0) :
    TaylorSeries.truncate M P = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  simpa only [decide_eq_true_eq] using not_lt_of_ge (hM.trans (hP p hp))

namespace BandExpansion

theorem backgroundFactor_repeatsBelow (K : BandChildren m d) (M : ℝ)
    (τ : TaylorTerm m d) (l : Fin m) :
    TaylorSeries.RepeatsBelow M (backgroundFactor K M τ l) := by
  unfold backgroundFactor
  split_ifs
  · exact TaylorSeries.RepeatsBelow.one M
  · exact TaylorSeries.RepeatsBelow.expTrunc _
      (TaylorSeries.positive_smul _ (backgroundIncrement_positive K l)) M

theorem backgroundProduct_repeatsBelow (K : BandChildren m d) (M : ℝ)
    (τ : TaylorTerm m d) (ls : List (Fin m)) :
    TaylorSeries.RepeatsBelow M (backgroundProduct K M τ ls) := by
  induction ls with
  | nil => exact TaylorSeries.RepeatsBelow.one M
  | cons l ls ih =>
      exact TaylorSeries.RepeatsBelow.mulTrunc (backgroundFactor_lowerBound K M τ l)
        (backgrounds_lowerBound K M τ ls) (backgroundFactor_repeatsBelow K M τ l) ih

theorem positiveExpansion_lowerBound (F : FlagSignature m k) (K : BandChildren m d)
    (M : ℝ) (τ : TaylorTerm m d) : TaylorSeries.LowerBound 0 (positiveExpansion F K M τ) := by
  have hX : TaylorSeries.LowerBound 0 (rootRateArgument F K M τ) :=
    fun p hp => (rootRateArgument_positive F K M τ p hp).le
  simpa only [zero_add, positiveExpansion, rootRateArgument] using TaylorSeries.lowerBound_mulTrunc
    (backgrounds_lowerBound K M τ (List.finRange m)) (TaylorSeries.lowerBound_expTrunc (M := M) hX)

/-- Every nonzero whole-positive occurrence repeats inside the ORIGINAL
finite expansion, with its multiplied exponent and exact raw factor count. -/
theorem positiveExpansion_repeatsBelow (F : FlagSignature m k) (K : BandChildren m d)
    (M : ℝ) (τ : TaylorTerm m d) : TaylorSeries.RepeatsBelow M (positiveExpansion F K M τ) := by
  have hX : TaylorSeries.LowerBound 0 (rootRateArgument F K M τ) :=
    fun p hp => (rootRateArgument_positive F K M τ p hp).le
  exact TaylorSeries.RepeatsBelow.mulTrunc (backgrounds_lowerBound K M τ (List.finRange m))
    (TaylorSeries.lowerBound_expTrunc hX) (backgroundProduct_repeatsBelow K M τ _)
    (TaylorSeries.RepeatsBelow.expTrunc _ (rootRateArgument_positive F K M τ) M)

theorem positiveExpansion_eq_nil_of_nonpos (F : FlagSignature m k) (K : BandChildren m d)
    (M : ℝ) (hM : M ≤ 0) (τ : TaylorTerm m d) : positiveExpansion F K M τ = [] := by
  have hX : TaylorSeries.LowerBound 0 (rootRateArgument F K M τ) :=
    fun p hp => (rootRateArgument_positive F K M τ p hp).le
  have hraw : TaylorSeries.LowerBound 0
      (TaylorSeries.mul (backgroundProduct K M τ (List.finRange m))
        (TaylorSeries.expTrunc M (rootRateArgument F K M τ))) := by
    simpa only [zero_add, backgroundProduct] using TaylorSeries.lowerBound_mul
      (backgrounds_lowerBound K M τ (List.finRange m)) (TaylorSeries.lowerBound_expTrunc hX)
  exact TaylorSeries.truncate_eq_nil_of_lowerBound_nonneg _ hraw M hM

end BandExpansion

end Hilbert16.ExponentialMonomial
