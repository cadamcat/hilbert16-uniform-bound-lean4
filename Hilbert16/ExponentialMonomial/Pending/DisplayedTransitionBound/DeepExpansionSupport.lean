import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundSupport
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinBasic
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinExponential
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorPolynomialSeries
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Factors of complete finite band expansions -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d k : ℕ}

/-- Complete finite powers keep every factor in the original allowed set. -/
theorem TaylorSeries.fullPower_factorsWithin (D : Finset (Fin m × Space d))
    (x : TaylorSeries m d) (hx : FactorsWithin D x) (N : ℕ) : FactorsWithin D (fullPower x N) := by
  induction N with
  | zero => exact (factorsWithin_basic D).1
  | succ N ih => exact (factorsWithin_basic D).2.2.2.1 _ _ ih hx

/-- Increasing the analytic Taylor order creates no new atlas factors. -/
theorem TaylorSeries.exponentialPolynomial_factorsWithin (D : Finset (Fin m × Space d))
    (x : TaylorSeries m d) (hx : FactorsWithin D x) (N : ℕ) :
    FactorsWithin D (exponentialPolynomial N x) := by
  intro p hp f hf
  obtain ⟨r, _, hp⟩ := List.mem_flatMap.mp hp
  exact (factorsWithin_basic D).2.2.1 _ _ (fullPower_factorsWithin D x hx r) p hp f hf

/-- Descending rate expansions introduce only zero-prefix background
children; their dependent scale multipliers have no atlas factors. -/
theorem BandExpansion.rateDifference_factorsWithin (F : FlagSignature m k)
    (K : BandChildren m d) (M : ℝ) (l : Fin m) :
    TaylorSeries.FactorsWithin (backgroundChildFactorSet K) (rateDifference F K M l) := by
  induction hdiff : m - l.val using Nat.strong_induction_on generalizing l with
  | _ r ih =>
    rw [rateDifference]
    split_ifs
    · intro p hp; simp at hp
    · apply (TaylorSeries.factorsWithin_basic _).2.2.2.2.1
      apply (TaylorSeries.factorsWithin_basic _).2.2.2.1
      · apply (TaylorSeries.factorsWithin_basic _).2.2.2.2.2.2
        intro f hf
        simp [dependentScale] at hf
      · apply (TaylorSeries.factorsWithin_exponential _ _ ?_).2.1 M
        apply (TaylorSeries.factorsWithin_basic _).2.1
        · intro p hp f hf
          obtain ⟨q, _, hp⟩ := List.mem_flatMap.mp hp
          split_ifs at hp with hq
          · exact (TaylorSeries.factorsWithin_basic _).2.2.1 _ _
              (ih (m - q.1.val) (by omega) q.1 rfl) p hp f hf
          · simp at hp
        · exact backgroundIncrement_factorsWithin K l

/-- Both parts of the original positive expansion use only zero-prefix
background children, in every band and at every real cutoff. -/
theorem BandExpansion.positiveExpansion_factorsWithin (F : FlagSignature m k)
    (K : BandChildren m d) (M : ℝ) (τ : TaylorTerm m d) :
    TaylorSeries.FactorsWithin (backgroundChildFactorSet K) (positiveExpansion F K M τ) := by
  unfold positiveExpansion TaylorSeries.mulTrunc
  apply (TaylorSeries.factorsWithin_basic _).2.2.2.2.1
  apply (TaylorSeries.factorsWithin_basic _).2.2.2.1
  · exact backgroundProduct_factorsWithin K M τ (List.finRange m)
  · apply (TaylorSeries.factorsWithin_exponential _ _ ?_).2.2 M
    intro p hp f hf
    obtain ⟨l, _, hp⟩ := List.mem_flatMap.mp hp
    split_ifs at hp
    · exact (TaylorSeries.factorsWithin_basic _).2.2.1 _ _
        (rateDifference_factorsWithin F K M l) p hp f hf
    · simp at hp

/-- Every term before the last cutoff uses the original parent-factor
children and zero-prefix children, including all discarded terms. -/
theorem BandExpansion.fullTermSeries_factorsWithin (F : FlagSignature m k)
    (K : BandChildren m d) (terms : List (TaylorTerm m d)) (hd : d < m)
    (M : ℝ) (τ : TaylorTerm m d) (hτ : τ ∈ terms) :
    TaylorSeries.FactorsWithin (deepChildFactorSet K terms) (fullTermSeries F K hd M τ) := by
  apply (TaylorSeries.factorsWithin_basic _).2.2.2.2.2.1
  apply (TaylorSeries.factorsWithin_basic _).2.2.2.1
  · apply (TaylorSeries.factorsWithin_basic _).2.2.2.2.2.2
    intro f hf
    simp [baseTerm] at hf
  · apply (TaylorSeries.factorsWithin_basic _).2.2.2.1
    · exact factorProduct_factorsWithin_deep K terms τ hτ
    · intro p hp f hf
      exact Finset.mem_union_left _ (positiveExpansion_factorsWithin F K _ τ p hp f hf)

/-- The final cutoff preserves that same finite set of atlas factors. -/
theorem BandExpansion.expandTerm_factorsWithin (F : FlagSignature m k)
    (K : BandChildren m d) (terms : List (TaylorTerm m d)) (hd : d < m)
    (M : ℝ) (τ : TaylorTerm m d) (hτ : τ ∈ terms) :
    TaylorSeries.FactorsWithin (deepChildFactorSet K terms) (expandTerm F K hd M τ) :=
  (TaylorSeries.factorsWithin_basic _).2.2.2.2.1 M _ (fullTermSeries_factorsWithin F K terms hd M τ hτ)

end Hilbert16.ExponentialMonomial
