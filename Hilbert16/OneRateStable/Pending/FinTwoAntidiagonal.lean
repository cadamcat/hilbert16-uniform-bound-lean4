import Hilbert16.OneRateStable.Index
/-!
# Antidiagonals of two-variable exponents

A sum over the antidiagonal of a two-variable exponent is the iterated sum
over the antidiagonals of its slow order and of its fiber degree.
-/

noncomputable section

namespace Hilbert16.OneRateStable

/- Proof sketch. Rewrite the right side with `Finset.sum_product'` as a sum over
`antidiagonal j ×ˢ antidiagonal m` and apply `Finset.sum_nbij'` with the maps
`((a, b), (p, q)) ↦ (finTwoIndex a p, finTwoIndex b q)` and
`x ↦ ((x.1 0, x.2 0), (x.1 1, x.2 1))`. Membership uses `Finset.mem_antidiagonal`,
`finTwoIndex_add`, `finTwoIndex_zero`, `finTwoIndex_one` and `finTwoIndex_eta`
(evaluate `x.1 + x.2 = finTwoIndex j m` at `0` and `1`). -/
/-- The antidiagonal of a two-variable exponent splits into the antidiagonals of
its two coordinates. -/
theorem sum_antidiagonal_finTwoIndex {M : Type*} [AddCommMonoid M] (j m : ℕ)
    (f : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) → M) :
    ∑ x ∈ Finset.antidiagonal (finTwoIndex j m), f x =
      ∑ p ∈ Finset.antidiagonal j, ∑ q ∈ Finset.antidiagonal m,
        f (finTwoIndex p.1 q.1, finTwoIndex p.2 q.2) := by
  classical
  rw [← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun x : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) =>
      ((x.1 0, x.2 0), (x.1 1, x.2 1)))
    (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
      (finTwoIndex z.1.1 z.2.1, finTwoIndex z.1.2 z.2.2))
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_product]
    have hx' := Finset.mem_antidiagonal.mp hx
    constructor
    · apply Finset.mem_antidiagonal.mpr
      have h := congrArg (fun n : Fin 2 →₀ ℕ => n 0) hx'
      simpa using h
    · apply Finset.mem_antidiagonal.mpr
      have h := congrArg (fun n : Fin 2 →₀ ℕ => n 1) hx'
      simpa using h
  · intro z hz
    rw [Finset.mem_antidiagonal]
    have hz' := Finset.mem_product.mp hz
    have hp := Finset.mem_antidiagonal.mp hz'.1
    have hq := Finset.mem_antidiagonal.mp hz'.2
    rw [finTwoIndex_add, hp, hq]
  · intro x _
    exact Prod.ext (finTwoIndex_eta _) (finTwoIndex_eta _)
  · intro z _
    exact Prod.ext (Prod.ext (by simp) (by simp)) (Prod.ext (by simp) (by simp))
  · intro x _
    exact congrArg f ((Prod.ext (finTwoIndex_eta x.1) (finTwoIndex_eta x.2)).symm)

end Hilbert16.OneRateStable
