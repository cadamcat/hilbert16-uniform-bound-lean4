import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepFactorMinimum
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveCoefficientCongruence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalPositiveSupport
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TruncatedProductValues
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientTruncateValue
import Hilbert16.ExponentialMonomial.Pending.TaylorMinExponentLowerBound
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
/-! # Exact expansion values with an individual cutoff for each factor occurrence -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d k : ℕ}

/-- Decreasing a positive expansion cutoff does not change its value below
the smaller cutoff, with every original coefficient multiplicity retained. -/
theorem BandExpansion.positiveExpansion_truncate_value (F : FlagSignature m k)
    (v : TermValuation m (d + 1)) (Z : ℂ) (K : BandChildren m d)
    (N M : ℝ) (hNM : N ≤ M) (τ : TaylorTerm m d) :
    TaylorSeries.value v Z (TaylorSeries.truncate N (positiveExpansion F K M τ)) =
      TaylorSeries.value v Z (positiveExpansion F K N τ) := by
  have hcoeff := positiveExpansion_coefficients_congr F v K K N M N hNM le_rfl τ
    (fun _ _ _ => rfl)
  have heq := TaylorSeries.CoefficientsEqBelow.truncate_value v Z N _ _ hcoeff
  have hid : TaylorSeries.truncate N (positiveExpansion F K N τ) =
      positiveExpansion F K N τ := TaylorSeries.truncate_idempotent N _
  exact heq.trans (congrArg (TaylorSeries.value v Z) hid)

/-- The original expansion equals a finite sum over the original factor
product. Each occurrence evaluates its positive expansion at exactly the
remaining cutoff, even if that cutoff is nonpositive. -/
theorem BandExpansion.expandTerm_value_occurrences (F : FlagSignature m k)
    (v : TermValuation m (d + 1)) (Z : ℂ) (K : BandChildren m d)
    (hd : d < m) (M : ℝ) (τ : TaylorTerm m d) :
    TaylorSeries.value v Z (expandTerm F K hd M τ) =
      ((factorProduct K τ).map fun p =>
        TaylorSeries.weight Z (τ.rate ⟨d, hd⟩ + p.1) * (baseTerm τ).value v * p.2.value v *
          TaylorSeries.value v Z (positiveExpansion F K (M - τ.rate ⟨d, hd⟩ - p.1) τ)).sum := by
  let P := factorProduct K τ
  let e := τ.rate ⟨d, hd⟩
  let Mp := M - e - min 0 (TaylorSeries.minExponent P)
  have hshape : expandTerm F K hd M τ =
      TaylorSeries.truncate M (TaylorSeries.shift e
        (TaylorSeries.mul [(0, baseTerm τ)] (TaylorSeries.mul P (positiveExpansion F K Mp τ)))) := rfl
  rw [hshape, TaylorSeries.value_shift_base_product_occurrences]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have hmin : min 0 (TaylorSeries.minExponent P) ≤ p.1 :=
    (min_le_right _ _).trans (TaylorSeries.minExponent_lowerBound P p hp)
  have hcut : M - e - p.1 ≤ Mp := by dsimp [Mp]; linarith
  rw [positiveExpansion_truncate_value F v Z K _ Mp hcut τ]

/-- The difference from the actual positive multiplier is the exact sum
of weighted positive errors at the occurrencewise cutoffs. -/
theorem BandExpansion.factorProduct_positive_error_occurrences (F : FlagSignature m k)
    (v : TermValuation m (d + 1)) (Z X : ℂ) (K : BandChildren m d)
    (hd : d < m) (M : ℝ) (τ : TaylorTerm m d) :
    TaylorSeries.weight Z (τ.rate ⟨d, hd⟩) * (baseTerm τ).value v *
        TaylorSeries.value v Z (factorProduct K τ) * X -
      TaylorSeries.value v Z (expandTerm F K hd M τ) =
      ((factorProduct K τ).map fun p =>
        TaylorSeries.weight Z (τ.rate ⟨d, hd⟩ + p.1) * (baseTerm τ).value v * p.2.value v *
          (X - TaylorSeries.value v Z (positiveExpansion F K (M - τ.rate ⟨d, hd⟩ - p.1) τ))).sum := by
  rw [expandTerm_value_occurrences]
  generalize factorProduct K τ = P
  induction P with
  | nil => simp [TaylorSeries.value]
  | cons p P ih =>
    simp only [TaylorSeries.value, List.map_cons, List.sum_cons,
      TaylorSeries.weight_add_exact] at ih ⊢
    linear_combination ih

end Hilbert16.ExponentialMonomial
