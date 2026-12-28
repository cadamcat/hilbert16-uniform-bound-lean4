import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepExpansionSupport
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateArgumentOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleProductCoefficients
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundSupport
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinBasic
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Original atlas support and dependent-scale structure of rate arguments -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial.BandExpansion

open Hilbert16.Blueprint

variable {m d k : ℕ}

theorem rateArgument_scaleProducts (F : FlagSignature m k) (K : BandChildren m d)
    (M : ℝ) (l : Fin m) (hdl : d < l.val) :
    TaylorSeries.ScaleProducts F (rateArgument F K M l) := by
  apply TaylorSeries.ScaleProducts.append
  · intro p hp
    obtain ⟨q, _, hp⟩ := List.mem_flatMap.mp hp
    split_ifs at hp with hq
    · exact (TaylorSeries.ScaleProducts.smul _
        (rateDifference_scaleProducts F K M q.1 (by omega))) p hp
    · exact False.elim (List.not_mem_nil hp)
  · exact backgroundIncrement_scaleProducts K l

theorem rateArgument_factorsWithin (F : FlagSignature m k) (K : BandChildren m d)
    (M : ℝ) (l : Fin m) :
    TaylorSeries.FactorsWithin (backgroundChildFactorSet K) (rateArgument F K M l) := by
  apply (TaylorSeries.factorsWithin_basic _).2.1
  · intro p hp f hf
    obtain ⟨q, _, hp⟩ := List.mem_flatMap.mp hp
    split_ifs at hp with hq
    · exact (TaylorSeries.factorsWithin_basic _).2.2.1 _ _
        (rateDifference_factorsWithin F K M q.1) p hp f hf
    · exact False.elim (List.not_mem_nil hp)
  · exact backgroundIncrement_factorsWithin K l

theorem rateArgument_factorsWithin_deep (F : FlagSignature m k) (K : BandChildren m d)
    (M : ℝ) (l : Fin m) (terms : List (TaylorTerm m d)) :
    TaylorSeries.FactorsWithin (deepChildFactorSet K terms) (rateArgument F K M l) := by
  intro p hp f hf
  exact Finset.mem_union_left _ (rateArgument_factorsWithin F K M l p hp f hf)

end Hilbert16.ExponentialMonomial.BandExpansion
