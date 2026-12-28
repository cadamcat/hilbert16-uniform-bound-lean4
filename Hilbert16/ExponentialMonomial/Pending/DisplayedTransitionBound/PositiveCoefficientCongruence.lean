import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateCoefficientCongruence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalPositiveCoefficients
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientBelowExponential
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientBelowProductTruncate
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
/-! # Positive expansion coefficients from equal finite increments -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d k : ℕ}

/-- The original finite background fold preserves increment coefficient
agreement, with all list multiplicities and both formal cutoffs retained. -/
theorem BandExpansion.backgroundProduct_coefficients_congr
    (v : TermValuation m (d + 1)) (K1 K2 : BandChildren m d)
    (N M1 M2 : ℝ) (hN1 : N ≤ M1) (hN2 : N ≤ M2) (τ : TaylorTerm m d)
    (hinc : ∀ l, TaylorSeries.CoefficientsEqBelow v N (backgroundIncrement K1 l) (backgroundIncrement K2 l))
    (ls : List (Fin m)) :
    TaylorSeries.CoefficientsEqBelow v N
      (ls.foldr (fun l acc => TaylorSeries.mulTrunc M1 (backgroundFactor K1 M1 τ l) acc) TaylorSeries.one)
      (ls.foldr (fun l acc => TaylorSeries.mulTrunc M2 (backgroundFactor K2 M2 τ l) acc) TaylorSeries.one) := by
  induction ls with
  | nil => exact fun _ _ => rfl
  | cons l ls ih =>
    simpa only [List.foldr_cons] using TaylorSeries.CoefficientsEqBelow.mulTrunc
      v N M1 M2 0 0 _ _ _ _ hN1 hN2
      (backgroundFactor_lowerBound K1 M1 τ l) (backgroundFactor_lowerBound K2 M2 τ l)
      (backgrounds_lowerBound K1 M1 τ ls) (backgrounds_lowerBound K2 M2 τ ls)
      (by simpa only [sub_zero] using backgroundFactor_coefficients_congr v K1 K2 N M1 M2 hN1 hN2 τ l (hinc l))
      (by simpa only [sub_zero] using ih)

/-- Every formal rate difference and background product in the positive
expansion depends only on the increment coefficients below its cutoff. -/
theorem BandExpansion.positiveExpansion_coefficients_congr
    (F : FlagSignature m k) (v : TermValuation m (d + 1)) (K1 K2 : BandChildren m d)
    (N M1 M2 : ℝ) (hN1 : N ≤ M1) (hN2 : N ≤ M2) (τ : TaylorTerm m d)
    (hinc : ∀ l, TaylorSeries.CoefficientsEqBelow v N (backgroundIncrement K1 l) (backgroundIncrement K2 l)) :
    TaylorSeries.CoefficientsEqBelow v N
      (positiveExpansion F K1 M1 τ) (positiveExpansion F K2 M2 τ) := by
  let rates := fun (K : BandChildren m d) (M : ℝ) =>
    (List.finRange m).flatMap fun l =>
      if d < l.val then TaylorSeries.smul (-(τ.rate l : ℂ)) (rateDifference F K M l) else []
  have hrates : TaylorSeries.CoefficientsEqBelow v N (rates K1 M1) (rates K2 M2) := by
    apply TaylorSeries.CoefficientsEqBelow.flatMap
    intro l _
    by_cases hl : d < l.val
    · simpa only [ite_eq_left hl] using TaylorSeries.CoefficientsEqBelow.smul v N (-(τ.rate l : ℂ)) _ _
        (rateDifference_coefficients_congr F v K1 K2 N M1 M2 hN1 hN2 hinc l)
    · exact fun _ _ => by simp only [ite_eq_right hl]
  have hpositive (K : BandChildren m d) (M : ℝ) : TaylorSeries.Positive (rates K M) := by
    apply TaylorSeries.positive_flatMap
    intro l _
    by_cases hl : d < l.val
    · simpa only [ite_eq_left hl] using TaylorSeries.positive_smul (-(τ.rate l : ℂ))
        (rateDifference_positive F K M l)
    · simpa only [ite_eq_right hl] using (TaylorSeries.positive_nil : TaylorSeries.Positive ([] : TaylorSeries m (d + 1)))
  have hexp := TaylorSeries.CoefficientsEqBelow.expTrunc v N M1 M2 _ _ hN1 hN2
    (hpositive K1 M1) (hpositive K2 M2) hrates
  exact TaylorSeries.CoefficientsEqBelow.mulTrunc v N M1 M2 0 0 _ _ _ _ hN1 hN2
    (backgrounds_lowerBound K1 M1 τ (List.finRange m)) (backgrounds_lowerBound K2 M2 τ (List.finRange m))
    (TaylorSeries.lowerBound_expTrunc (hpositive K1 M1).lowerBound)
    (TaylorSeries.lowerBound_expTrunc (hpositive K2 M2).lowerBound)
    (by simpa only [sub_zero] using backgroundProduct_coefficients_congr v K1 K2 N M1 M2 hN1 hN2 τ hinc (List.finRange m))
    (by simpa only [sub_zero] using hexp)

end Hilbert16.ExponentialMonomial
