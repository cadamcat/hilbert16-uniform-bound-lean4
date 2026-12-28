import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ExponentialMembershipBelow
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateMembershipBelow
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SeriesMembershipBelow
import Hilbert16.ExponentialMonomial.Pending.TaylorPositiveExpansionCoefficients
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Literal occurrences in positive band expansions -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d k : ℕ}

theorem BandExpansion.backgroundFactor_members_congr
    (K1 K2 : BandChildren m d) (N M1 M2 : ℝ) (hN1 : N ≤ M1) (hN2 : N ≤ M2)
    (τ : TaylorTerm m d) (l : Fin m)
    (hinc : TaylorSeries.MembersEqBelow N (backgroundIncrement K1 l) (backgroundIncrement K2 l)) :
    TaylorSeries.MembersEqBelow N (backgroundFactor K1 M1 τ l) (backgroundFactor K2 M2 τ l) := by
  unfold backgroundFactor
  split_ifs
  · exact TaylorSeries.MembersEqBelow.refl _ _
  · exact (hinc.smul (τ.background l : ℂ)).expTrunc hN1 hN2
      (TaylorSeries.positive_smul _ (backgroundIncrement_positive K1 l))
      (TaylorSeries.positive_smul _ (backgroundIncrement_positive K2 l))

theorem BandExpansion.backgroundProduct_members_congr
    (K1 K2 : BandChildren m d) (N M1 M2 : ℝ) (hN1 : N ≤ M1) (hN2 : N ≤ M2)
    (τ : TaylorTerm m d)
    (hinc : ∀ l, TaylorSeries.MembersEqBelow N (backgroundIncrement K1 l) (backgroundIncrement K2 l))
    (ls : List (Fin m)) :
    TaylorSeries.MembersEqBelow N
      (ls.foldr (fun l acc => TaylorSeries.mulTrunc M1 (backgroundFactor K1 M1 τ l) acc) TaylorSeries.one)
      (ls.foldr (fun l acc => TaylorSeries.mulTrunc M2 (backgroundFactor K2 M2 τ l) acc) TaylorSeries.one) := by
  induction ls with
  | nil => exact TaylorSeries.MembersEqBelow.refl _ _
  | cons l ls ih =>
      exact (backgroundFactor_members_congr K1 K2 N M1 M2 hN1 hN2 τ l (hinc l)).mulTrunc ih hN1 hN2
        (backgroundFactor_lowerBound K1 M1 τ l) (backgroundFactor_lowerBound K2 M2 τ l)
        (backgrounds_lowerBound K1 M1 τ ls) (backgrounds_lowerBound K2 M2 τ ls)

/-- Increment occurrence agreement propagates to the complete original
positive expansion, without evaluating or combining its coefficients. -/
theorem BandExpansion.positiveExpansion_members_congr
    (F : FlagSignature m k) (K1 K2 : BandChildren m d)
    (N M1 M2 : ℝ) (hN1 : N ≤ M1) (hN2 : N ≤ M2) (τ : TaylorTerm m d)
    (hinc : ∀ l, TaylorSeries.MembersEqBelow N (backgroundIncrement K1 l) (backgroundIncrement K2 l)) :
    TaylorSeries.MembersEqBelow N
      (positiveExpansion F K1 M1 τ) (positiveExpansion F K2 M2 τ) := by
  let rates := fun (K : BandChildren m d) (M : ℝ) =>
    (List.finRange m).flatMap fun l =>
      if d < l.val then TaylorSeries.smul (-(τ.rate l : ℂ)) (rateDifference F K M l) else []
  have hrates : TaylorSeries.MembersEqBelow N (rates K1 M1) (rates K2 M2) := by
    apply TaylorSeries.MembersEqBelow.flatMap
    intro l _
    by_cases hl : d < l.val
    · simpa only [ite_eq_left hl] using
        (rateDifference_members_congr F K1 K2 N M1 M2 hN1 hN2 hinc l).smul (-(τ.rate l : ℂ))
    · simp only [ite_eq_right hl]
      exact TaylorSeries.MembersEqBelow.refl _ _
  have hpositive (K : BandChildren m d) (M : ℝ) : TaylorSeries.Positive (rates K M) := by
    apply TaylorSeries.positive_flatMap
    intro l _
    by_cases hl : d < l.val
    · simpa only [ite_eq_left hl] using TaylorSeries.positive_smul (-(τ.rate l : ℂ))
        (rateDifference_positive F K M l)
    · simpa only [ite_eq_right hl] using (TaylorSeries.positive_nil : TaylorSeries.Positive ([] : TaylorSeries m (d + 1)))
  have hexp := hrates.expTrunc hN1 hN2 (hpositive K1 M1) (hpositive K2 M2)
  exact (backgroundProduct_members_congr K1 K2 N M1 M2 hN1 hN2 τ hinc (List.finRange m)).mulTrunc
    hexp hN1 hN2
    (backgrounds_lowerBound K1 M1 τ (List.finRange m)) (backgrounds_lowerBound K2 M2 τ (List.finRange m))
    (TaylorSeries.lowerBound_expTrunc (hpositive K1 M1).lowerBound)
    (TaylorSeries.lowerBound_expTrunc (hpositive K2 M2).lowerBound)

end Hilbert16.ExponentialMonomial
