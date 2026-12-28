import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveCoefficientCongruence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalPositiveCoefficients
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientBelowProduct
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientTruncateValue
import Hilbert16.ExponentialMonomial.Pending.TaylorMinExponentLowerBound
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
/-! # Adjusting the positive cutoff at an attained finite factor minimum -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d k : ℕ}

/-- A nonempty finite series has an attained exponent lower bound,
independently of the sentinel used by minExponent. -/
theorem TaylorSeries.exists_attained_lowerBound (P : TaylorSeries m d) (hP : P ≠ []) :
    ∃ p ∈ P, LowerBound p.1 P := by
  induction P with
  | nil => exact (hP rfl).elim
  | cons p ps ih =>
      by_cases hps : ps = []
      · subst ps
        refine ⟨p, List.mem_cons_self, ?_⟩
        intro q hq
        obtain rfl := List.mem_singleton.mp hq
        exact le_rfl
      · obtain ⟨q, hq, hqL⟩ := ih hps
        by_cases hpq : p.1 ≤ q.1
        · refine ⟨p, List.mem_cons_self, ?_⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact le_rfl
          · exact hpq.trans (hqL r hr)
        · refine ⟨q, List.mem_cons_of_mem _ hq, ?_⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact le_of_lt (lt_of_not_ge hpq)
          · exact hqL r hr

/-- The outer-truncated expansion can use the actual finite factor
minimum. The factor lower bound preserves every relevant coefficient,
including when that minimum is positive. -/
theorem BandExpansion.expandTerm_value_at_attained_factor_minimum
    (F : FlagSignature m k) (K : BandChildren m d) (hd : d < m)
    (M : ℝ) (τ : TaylorTerm m d) (p : ℝ × TaylorTerm m (d + 1))
    (hp : p ∈ factorProduct K τ)
    (hmin : TaylorSeries.LowerBound p.1 (factorProduct K τ))
    (v : TermValuation m (d + 1)) (Z : ℂ) :
    TaylorSeries.value v Z (expandTerm F K hd M τ) =
      TaylorSeries.value v Z (TaylorSeries.truncate M (TaylorSeries.shift (τ.rate ⟨d, hd⟩)
        (TaylorSeries.mul [(0, baseTerm τ)] (TaylorSeries.mul (factorProduct K τ)
          (positiveExpansion F K (M - τ.rate ⟨d, hd⟩ - p.1) τ))))) := by
  let P := factorProduct K τ
  let e := τ.rate ⟨d, hd⟩
  let M0 := M - e - min 0 (TaylorSeries.minExponent P)
  let M1 := M - e - p.1
  have hpmin : min 0 (TaylorSeries.minExponent P) ≤ p.1 :=
    (min_le_right _ _).trans (TaylorSeries.minExponent_lowerBound P p hp)
  have hM : M1 ≤ M0 := by dsimp [M1, M0]; linarith
  have hpos := positiveExpansion_coefficients_congr F v K K M1 M0 M1 hM le_rfl τ
    (fun _ _ _ => rfl)
  have hprod : TaylorSeries.CoefficientsEqBelow v (M - e)
      (TaylorSeries.mul P (positiveExpansion F K M0 τ))
      (TaylorSeries.mul P (positiveExpansion F K M1 τ)) := by
    apply TaylorSeries.CoefficientsEqBelow.mul v (M - e) p.1 0 P P _ _ hmin hmin
      (positiveExpansion_nonnegative F K M0 τ) (positiveExpansion_nonnegative F K M1 τ)
    · exact fun _ _ => rfl
    · exact hpos
  have hvalue := TaylorSeries.CoefficientsEqBelow.truncate_value v Z (M - e) _ _ hprod
  change TaylorSeries.value v Z (TaylorSeries.truncate M (TaylorSeries.shift e
      (TaylorSeries.mul [(0, baseTerm τ)] (TaylorSeries.mul P (positiveExpansion F K M0 τ))))) = _
  rw [truncate_shift_baseTerm_value, truncate_shift_baseTerm_value]
  exact congrArg (fun q => TaylorSeries.weight Z e * (baseTerm τ).value v * q) hvalue

end Hilbert16.ExponentialMonomial
