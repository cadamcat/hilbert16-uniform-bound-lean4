import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Removing right product terms that cannot reach a given exponent -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

variable {m d : ℕ}

private theorem coeffAt_map_add_truncate (L M c a : ℝ) (τ : TaylorTerm m d)
    (y : TaylorSeries m d) (ha : L ≤ a) (hc : c < L + M) :
    TaylorSeries.coeffAt c
        ((TaylorSeries.truncate M y).map fun q => (a + q.1, τ.mul q.2)) =
      TaylorSeries.coeffAt c (y.map fun q => (a + q.1, τ.mul q.2)) := by
  unfold TaylorSeries.coeffAt TaylorSeries.truncate
  rw [List.filter_map, List.map_map, List.filter_map, List.map_map]
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro q _
  by_cases heq : a + q.1 = c
  · have hcut : q.1 < M := by
      linarith
    simp [heq, hcut]
  · simp [heq]

/- Source: 04-calculus.tex:245–268,292–303,315–346.
Distribute coeffAt over each original left entry's mapped right list. For a
left exponent a>=L, any discarded right exponent b>=M has a+b>=L+M>c.
Its filter never contributes; every retained entry is literally unchanged.
Keep the original order of both finite lists and all term multiplicities.
-/
/-- A right truncation preserves the exact product coefficient under the
literal lower-bound allowance supplied by the left support.
Source: 04-calculus.tex:245–268,292–303,315–346. -/
theorem TaylorSeries.coeffAt_mul_truncate_right (L M c : ℝ)
    (x y : TaylorSeries m d) (hx : TaylorSeries.LowerBound L x)
    (hc : c < L + M) :
    TaylorSeries.coeffAt c (TaylorSeries.mul x (TaylorSeries.truncate M y)) =
      TaylorSeries.coeffAt c (TaylorSeries.mul x y) := by
  induction x with
  | nil => rfl
  | cons p x ih =>
      have hx' : TaylorSeries.LowerBound L x := fun q hq =>
        hx q (List.mem_cons_of_mem _ hq)
      have hp : L ≤ p.1 := hx p List.mem_cons_self
      change TaylorSeries.coeffAt c
          ((TaylorSeries.truncate M y).map (fun q => (p.1 + q.1, p.2.mul q.2)) ++
            TaylorSeries.mul x (TaylorSeries.truncate M y)) =
        TaylorSeries.coeffAt c
          (y.map (fun q => (p.1 + q.1, p.2.mul q.2)) ++
            TaylorSeries.mul x y)
      rw [TaylorSeries.coeffAt_append, TaylorSeries.coeffAt_append, ih hx']
      congr 1
      exact coeffAt_map_add_truncate L M c p.1 p.2 y hp hc

end Hilbert16.ExponentialMonomial
