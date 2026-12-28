import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueAppend
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
/-! # Occurrencewise values of truncated finite products -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

variable {m d : ℕ}

/-- Exponent weights multiply without a sign restriction on either exponent. -/
theorem TaylorSeries.weight_add_exact (Z : ℂ) (a b : ℝ) :
    weight Z (a + b) = weight Z a * weight Z b := by
  unfold weight
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Distribute the last cutoff over the original left occurrences. Each
right factor has its own residual cutoff, and multiplicities are retained. -/
theorem TaylorSeries.value_mulTrunc_occurrences (v : TermValuation m d)
    (Z : ℂ) (M : ℝ) (P Y : TaylorSeries m d) :
    value v Z (mulTrunc M P Y) =
      (P.map fun p => weight Z p.1 * p.2.value v *
        value v Z (truncate (M - p.1) Y)).sum := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    have hshape : mulTrunc M (p :: P) Y =
        truncate M (mul [(p.1, p.2)] Y) ++ mulTrunc M P Y := by
      simp only [mulTrunc, mul, List.flatMap_cons, List.flatMap_singleton,
        List.flatMap_nil, List.filter_nil, List.append_nil, truncate, List.filter_append]
    have hsingle : value v Z (truncate M (mul [(p.1, p.2)] Y)) =
        weight Z p.1 * p.2.value v * value v Z (truncate (M - p.1) Y) := by
      have hlist : mul [(p.1, p.2)] Y = shift p.1 (mul [(0, p.2)] Y) := by
        simp only [mul, shift, List.flatMap_singleton, List.map_map]
        congr 1
        funext q
        simp only [Function.comp_apply, zero_add]
        congr 1
        exact add_comm _ _
      rw [hlist, truncate_shift_baseTerm_value]
    rw [hshape, value_append, hsingle, ih, List.map_cons, List.sum_cons]

/-- Extracting a common shift and base coefficient commutes with the
occurrencewise residual cutoffs of the finite factor product. -/
theorem TaylorSeries.value_shift_base_product_occurrences (v : TermValuation m d)
    (Z : ℂ) (M e : ℝ) (b0 : TaylorTerm m d) (P Y : TaylorSeries m d) :
    value v Z (truncate M (shift e (mul [(0, b0)] (mul P Y)))) =
      (P.map fun p => weight Z (e + p.1) * b0.value v * p.2.value v *
        value v Z (truncate (M - e - p.1) Y)).sum := by
  rw [truncate_shift_baseTerm_value]
  change weight Z e * b0.value v * value v Z (mulTrunc (M - e) P Y) = _
  rw [value_mulTrunc_occurrences]
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, weight_add_exact] at ih ⊢
    rw [ih]
    ring

end Hilbert16.ExponentialMonomial
