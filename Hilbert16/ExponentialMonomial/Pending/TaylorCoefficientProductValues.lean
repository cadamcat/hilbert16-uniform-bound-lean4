import Hilbert16.ExponentialMonomial.Pending.TaylorTermValueMul
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
/-! # Evaluated coefficients of the full finite Taylor product -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

variable {m d : ℕ}

private theorem coeffAt_map_mul (c : ℝ) (p : ℝ × TaylorTerm m d)
    (y : TaylorSeries m d) :
    TaylorSeries.coeffAt c
        (y.map fun q => (p.1 + q.1, p.2.mul q.2)) =
      (TaylorSeries.coeffAt (c - p.1) y).map (fun τ => p.2.mul τ) := by
  have hpred : (fun q : ℝ × TaylorTerm m d => decide (p.1 + q.1 = c)) =
      (fun q => decide (q.1 = c - p.1)) := by
    funext q
    apply decide_eq_decide.mpr
    constructor <;> intro h <;> linarith
  unfold TaylorSeries.coeffAt
  simp only [List.filter_map, List.map_map, Function.comp_def]
  rw [hpred]

private theorem coeffAt_mul_flatMap (c : ℝ) (x y : TaylorSeries m d) :
    TaylorSeries.coeffAt c (TaylorSeries.mul x y) =
      x.flatMap fun p =>
        (TaylorSeries.coeffAt (c - p.1) y).map (fun τ => p.2.mul τ) := by
  induction x with
  | nil => rfl
  | cons p xs ih =>
    rw [show TaylorSeries.mul (p :: xs) y =
      y.map (fun q => (p.1 + q.1, p.2.mul q.2)) ++ TaylorSeries.mul xs y by rfl]
    rw [TaylorSeries.coeffAt_append, List.flatMap_cons]
    rw [coeffAt_map_mul, ih]

private theorem value_mul_sum (v : TermValuation m d) (τ : TaylorTerm m d)
    (z : List (TaylorTerm m d)) :
    ((z.map fun σ => TaylorTerm.value v (τ.mul σ)).sum) =
      TaylorTerm.value v τ * ((z.map fun σ => TaylorTerm.value v σ).sum) := by
  induction z with
  | nil => simp
  | cons σ zs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [TaylorTerm.value_mul, ih]
    ring

/- Source: 04-calculus.tex:245–268,315–346.
Unfold TaylorSeries.mul and coeffAt; distribute filter/map/sum over the
original left list. For fixed p, p.1+q.1=c iff q.1=c-p.1. Apply the existing
TaylorTerm.value_mul, then factor out the fixed left coefficient value.
Keep all original list multiplicities, including negative exponent terms.
-/
/-- The evaluated coefficient of a full finite product is its exact finite
convolution, with no positivity or cutoff-order assumption.
Source: 04-calculus.tex:245–268,315–346. -/
theorem TaylorSeries.coeffAt_value_mul (v : TermValuation m d)
    (x y : TaylorSeries m d) (c : ℝ) :
    ((TaylorSeries.coeffAt c (TaylorSeries.mul x y)).map
        fun τ => TaylorTerm.value v τ).sum =
      (x.map fun p => TaylorTerm.value v p.2 *
        ((TaylorSeries.coeffAt (c - p.1) y).map
          fun σ => TaylorTerm.value v σ).sum).sum := by
  induction x with
  | nil => simp [TaylorSeries.mul, TaylorSeries.coeffAt]
  | cons p xs ih =>
    rw [show TaylorSeries.mul (p :: xs) y =
      y.map (fun q => (p.1 + q.1, p.2.mul q.2)) ++ TaylorSeries.mul xs y by rfl]
    rw [TaylorSeries.coeffAt_append]
    simp only [List.map_append, List.sum_append]
    rw [coeffAt_map_mul, ih]
    simp only [List.map_map, Function.comp_def, List.map_cons, List.sum_cons]
    rw [value_mul_sum]

end Hilbert16.ExponentialMonomial
