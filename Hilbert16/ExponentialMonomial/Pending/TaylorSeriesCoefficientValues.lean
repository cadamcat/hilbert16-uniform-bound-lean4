import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
/-! # Regrouping finite Taylor values by their exact exponents -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

variable {m d : ℕ}

/- Source: 04-calculus.tex:245–268,315–346.
Group the original finite list by the image of Prod.fst. Within each fiber,
weight Z p.1 is constant and can be factored out of the sum. The remaining
fiber list is exactly coeffAt c x. Use finite list/Finset sum interchange;
retain repeated terms and coefficients, even when their total value vanishes.
-/
/-- A finite Taylor value is the sum of its evaluated coefficient fibers,
with each original exponent carrying its original weight.
Source: 04-calculus.tex:245–268,315–346. -/
theorem TaylorSeries.value_eq_coeffAt_sum (v : TermValuation m d) (Z : ℂ)
    (x : TaylorSeries m d) :
    TaylorSeries.value v Z x =
      ∑ c ∈ (x.map Prod.fst).toFinset,
        TaylorSeries.weight Z c *
          ((TaylorSeries.coeffAt c x).map fun τ => TaylorTerm.value v τ).sum := by
  classical
  letI : BEq (ℝ × TaylorTerm m d) := instBEqOfDecidableEq
  have hcount (c : ℝ) (p : ℝ × TaylorTerm m d) (hp : p.1 = c) :
      (x.filter fun q => decide (q.1 = c)).count p = x.count p := by
    induction x with
    | nil => rfl
    | cons q qs ih =>
        by_cases hq : q.1 = c
        · simp [hq, List.count_cons, ih]
        · have hqp : q ≠ p := by
            intro h
            apply hq
            simpa [h] using hp
          simp [hq, List.count_cons, hqp, ih]
  let s := x.toFinset
  let t := (x.map Prod.fst).toFinset
  change (x.map fun p => TaylorSeries.weight Z p.1 * TaylorTerm.value v p.2).sum =
    ∑ c ∈ t, TaylorSeries.weight Z c *
      ((TaylorSeries.coeffAt c x).map fun τ => TaylorTerm.value v τ).sum
  have hleft :
      (x.map fun p => TaylorSeries.weight Z p.1 * TaylorTerm.value v p.2).sum =
        ∑ p ∈ s, (x.count p : ℂ) *
          (TaylorSeries.weight Z p.1 * TaylorTerm.value v p.2) := by
    simpa [s, nsmul_eq_mul] using
      (Finset.sum_list_map_count x
        (fun p => TaylorSeries.weight Z p.1 * TaylorTerm.value v p.2))
  have hkeys (c : ℝ) :
      (x.filter fun p => decide (p.1 = c)).toFinset = s.filter fun p => p.1 = c := by
    ext p
    simp [s, List.mem_toFinset]
  have hcoeff (c : ℝ) :
      ((TaylorSeries.coeffAt c x).map fun τ => TaylorTerm.value v τ).sum =
        ∑ p ∈ s.filter (fun p => p.1 = c),
          (x.count p : ℂ) * TaylorTerm.value v p.2 := by
    simp only [TaylorSeries.coeffAt, List.map_map, Function.comp_apply]
    rw [Finset.sum_list_map_count, hkeys c]
    simp only [Function.comp_apply]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' : p.1 = c := (Finset.mem_filter.mp hp).2
    rw [hcount c p hp']
    simp [nsmul_eq_mul]
  have hmem : ∀ p ∈ s, p.1 ∈ t := by
    intro p hp
    change p.1 ∈ (x.map Prod.fst).toFinset
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨p, List.mem_toFinset.mp hp, rfl⟩
  have hgroup :
      (∑ c ∈ t, ∑ p ∈ s.filter (fun p => p.1 = c),
          (x.count p : ℂ) *
            (TaylorSeries.weight Z p.1 * TaylorTerm.value v p.2)) =
        ∑ p ∈ s, (x.count p : ℂ) *
          (TaylorSeries.weight Z p.1 * TaylorTerm.value v p.2) := by
    simpa using
      (Finset.sum_fiberwise_of_maps_to (s := s) (t := t) (g := Prod.fst)
        hmem (fun p => (x.count p : ℂ) *
          (TaylorSeries.weight Z p.1 * TaylorTerm.value v p.2)))
  calc
    (x.map fun p => TaylorSeries.weight Z p.1 * TaylorTerm.value v p.2).sum =
        ∑ p ∈ s, (x.count p : ℂ) *
          (TaylorSeries.weight Z p.1 * TaylorTerm.value v p.2) := hleft
    _ = ∑ c ∈ t, ∑ p ∈ s.filter (fun p => p.1 = c),
          (x.count p : ℂ) *
            (TaylorSeries.weight Z p.1 * TaylorTerm.value v p.2) := hgroup.symm
    _ = ∑ c ∈ t, TaylorSeries.weight Z c *
          ((TaylorSeries.coeffAt c x).map fun τ => TaylorTerm.value v τ).sum := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [hcoeff c, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have hp' : p.1 = c := (Finset.mem_filter.mp hp).2
      simp [hp', mul_assoc, mul_comm, mul_left_comm]

end Hilbert16.ExponentialMonomial
