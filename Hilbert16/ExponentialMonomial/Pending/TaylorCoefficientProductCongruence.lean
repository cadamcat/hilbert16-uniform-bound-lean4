import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientProductValues
import Hilbert16.ExponentialMonomial.Pending.TaylorTermValueMul
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem TaylorSeries.coefficientValue_zero_of_not_mem
    (v : TermValuation m d) (x : TaylorSeries m d) (c : ℝ)
    (hc : c ∉ (x.map Prod.fst).toFinset) :
    TaylorSeries.coefficientValue v c x = 0 := by
  have hfilter : x.filter (fun p => decide (p.1 = c)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    have hne : p.1 ≠ c := by
      intro hpc
      apply hc
      apply List.mem_toFinset.mpr
      exact List.mem_map.mpr ⟨p, hp, hpc⟩
    simp [hne]
  simp [TaylorSeries.coefficientValue, TaylorSeries.coeffAt, hfilter]

private theorem TaylorSeries.coefficientValue_eq_fiber_sum
    (v : TermValuation m d) (x : TaylorSeries m d) (c : ℝ) :
    TaylorSeries.coefficientValue v c x =
      ∑ p ∈ x.toFinset.filter (fun p => p.1 = c),
        @List.count _ instBEqOfDecidableEq p x • TaylorTerm.value v p.2 := by
  classical
  unfold TaylorSeries.coefficientValue TaylorSeries.coeffAt
  rw [List.map_map, Finset.sum_list_map_count, List.toFinset_filter]
  apply Finset.sum_congr
  · ext p
    simp [decide_eq_true_eq]
  · intro p hp
    have hpc : p.1 = c := by
      exact (Finset.mem_filter.mp hp).2
    have hpred : decide (p.1 = c) = true := decide_eq_true hpc
    have hcount :
        @List.count _ instBEqOfDecidableEq p (x.filter (fun q => decide (q.1 = c))) =
          @List.count _ instBEqOfDecidableEq p x :=
      @List.count_filter _ instBEqOfDecidableEq (by infer_instance)
        (fun q => decide (q.1 = c)) p x hpred
    simpa only [Function.comp_apply] using
      congrArg (fun n : ℕ => n • TaylorTerm.value v p.2) hcount

private theorem list_sum_map_mul_left {α : Type} (a : ℂ) (l : List α) (f : α → ℂ) :
    (l.map fun x => a * f x).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private theorem TaylorSeries.coeffAt_value_mul_fiber
    (v : TermValuation m d) (x y : TaylorSeries m d) (c : ℝ) :
    ((TaylorSeries.coeffAt c (TaylorSeries.mul x y)).map
        fun τ => TaylorTerm.value v τ).sum =
      (x.map fun p => TaylorTerm.value v p.2 *
        TaylorSeries.coefficientValue v (c - p.1) y).sum := by
  induction x with
  | nil => simp [TaylorSeries.mul, TaylorSeries.coeffAt]
  | cons p xs ih =>
    have hmul : TaylorSeries.mul (p :: xs) y =
        y.map (fun q => (p.1 + q.1, p.2.mul q.2)) ++ TaylorSeries.mul xs y := rfl
    have hcoeff :
        TaylorSeries.coeffAt c (y.map (fun q => (p.1 + q.1, p.2.mul q.2))) =
          (TaylorSeries.coeffAt (c - p.1) y).map (fun τ => p.2.mul τ) := by
      unfold TaylorSeries.coeffAt
      rw [List.filter_map, List.map_map, List.map_map]
      have hpred :
          (fun q : ℝ × TaylorTerm m d => decide ((p.1 + q.1) = c)) =
            fun q => decide (q.1 = c - p.1) := by
        funext q
        apply decide_eq_decide.mpr
        constructor <;> intro h <;> linarith
      change (y.filter (fun q => decide (p.1 + q.1 = c))).map
          (fun q => p.2.mul q.2) =
        (y.filter (fun q => decide (q.1 = c - p.1))).map
          (fun q => p.2.mul q.2)
      rw [hpred]
    rw [hmul, TaylorSeries.coeffAt_append, hcoeff, List.map_append, List.sum_append,
      List.map_map, ih]
    change ((List.map (fun τ => TaylorTerm.value v (p.2.mul τ))
      (TaylorSeries.coeffAt (c - p.1) y)).sum) +
      (List.map (fun p => TaylorTerm.value v p.2 *
        TaylorSeries.coefficientValue v (c - p.1) y) xs).sum = _
    have hhead :
        ((TaylorSeries.coeffAt (c - p.1) y).map
          (fun τ => TaylorTerm.value v (p.2.mul τ))).sum =
          TaylorTerm.value v p.2 *
            ((TaylorSeries.coeffAt (c - p.1) y).map
              (fun τ => TaylorTerm.value v τ)).sum := by
      simpa only [TaylorTerm.value_mul] using
        (list_sum_map_mul_left (TaylorTerm.value v p.2)
          (TaylorSeries.coeffAt (c - p.1) y) (fun τ => TaylorTerm.value v τ))
    rw [hhead]
    change TaylorTerm.value v p.2 * TaylorSeries.coefficientValue v (c - p.1) y +
      (List.map (fun p => TaylorTerm.value v p.2 *
        TaylorSeries.coefficientValue v (c - p.1) y) xs).sum = _
    simp only [List.map_cons, List.sum_cons]

private theorem TaylorSeries.coefficientValue_mul_weighted
    (v : TermValuation m d) (x y : TaylorSeries m d) (c : ℝ) :
    TaylorSeries.coefficientValue v c (TaylorSeries.mul x y) =
      ∑ e ∈ (x.map Prod.fst).toFinset,
        TaylorSeries.coefficientValue v (c - e) y * TaylorSeries.coefficientValue v e x := by
  change ((TaylorSeries.coeffAt c (TaylorSeries.mul x y)).map
    (fun τ => TaylorTerm.value v τ)).sum = _
  rw [TaylorSeries.coeffAt_value_mul_fiber]
  rw [Finset.sum_list_map_count]
  have hswap :
      (∑ p ∈ x.toFinset, @List.count _ instBEqOfDecidableEq p x •
        (TaylorTerm.value v p.2 * TaylorSeries.coefficientValue v (c - p.1) y)) =
      ∑ p ∈ x.toFinset, @List.count _ instBEqOfDecidableEq p x •
        (TaylorSeries.coefficientValue v (c - p.1) y * TaylorTerm.value v p.2) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [mul_comm (TaylorTerm.value v p.2)
      (TaylorSeries.coefficientValue v (c - p.1) y)]
  calc
    (∑ p ∈ x.toFinset, @List.count _ instBEqOfDecidableEq p x •
        (TaylorTerm.value v p.2 * TaylorSeries.coefficientValue v (c - p.1) y)) =
        ∑ p ∈ x.toFinset, @List.count _ instBEqOfDecidableEq p x •
          (TaylorSeries.coefficientValue v (c - p.1) y * TaylorTerm.value v p.2) := hswap
    _ = ∑ e ∈ (x.map Prod.fst).toFinset,
          TaylorSeries.coefficientValue v (c - e) y * TaylorSeries.coefficientValue v e x := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := x.toFinset) (t := (x.map Prod.fst).toFinset) (g := Prod.fst)
        (fun p hp => by
          apply List.mem_toFinset.mpr
          exact List.mem_map.mpr ⟨p, List.mem_toFinset.mp hp, rfl⟩)
        (f := fun p => @List.count _ instBEqOfDecidableEq p x •
          (TaylorSeries.coefficientValue v (c - p.1) y * TaylorTerm.value v p.2))]
      apply Finset.sum_congr rfl
      intro e he
      calc
    (∑ p ∈ x.toFinset.filter (fun p => p.1 = e),
        @List.count _ instBEqOfDecidableEq p x •
            (TaylorSeries.coefficientValue v (c - p.1) y * TaylorTerm.value v p.2)) =
            TaylorSeries.coefficientValue v (c - e) y *
          ∑ p ∈ x.toFinset.filter (fun p => p.1 = e),
            @List.count _ instBEqOfDecidableEq p x •
                TaylorTerm.value v p.2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p hp
          have hpe : p.1 = e := (Finset.mem_filter.mp hp).2
          rw [hpe]
          simp only [nsmul_eq_mul]
          ring
        _ = TaylorSeries.coefficientValue v (c - e) y * TaylorSeries.coefficientValue v e x := by
          rw [← TaylorSeries.coefficientValue_eq_fiber_sum v x e]

/- Source: 04-calculus.tex:245–277,315–346.
Use coeffAt_value_mul, then weighted_value_eq_coefficients with the right
coefficient function. Extend the finite exponent sum to the union of the two
left exponent images; missing fibers have coefficient zero. Replace both
coefficient functions by hx and hy. No positivity is assumed.
-/
/-- coefficientValue mul congr.
Source: 04-calculus.tex:245–277,315–346. -/
theorem TaylorSeries.coefficientValue_mul_congr
    (v : TermValuation m d) (x x' y y' : TaylorSeries m d)
    (hx : ∀ c, TaylorSeries.coefficientValue v c x = TaylorSeries.coefficientValue v c x')
    (hy : ∀ c, TaylorSeries.coefficientValue v c y = TaylorSeries.coefficientValue v c y')
    (c : ℝ) :
    TaylorSeries.coefficientValue v c (TaylorSeries.mul x y) =
      TaylorSeries.coefficientValue v c (TaylorSeries.mul x' y') := by
  rw [TaylorSeries.coefficientValue_mul_weighted,
    TaylorSeries.coefficientValue_mul_weighted]
  let ex := (x.map Prod.fst).toFinset
  let ey := (x'.map Prod.fst).toFinset
  let all := ex ∪ ey
  calc
    (∑ e ∈ ex,
        TaylorSeries.coefficientValue v (c - e) y * TaylorSeries.coefficientValue v e x) =
        ∑ e ∈ all,
          TaylorSeries.coefficientValue v (c - e) y * TaylorSeries.coefficientValue v e x := by
      apply Finset.sum_subset
      · simp [all]
      · intro e he hne
        have hz := TaylorSeries.coefficientValue_zero_of_not_mem v x e (by simpa [ex] using hne)
        simp [hz]
    _ = ∑ e ∈ all,
          TaylorSeries.coefficientValue v (c - e) y' * TaylorSeries.coefficientValue v e x' := by
      apply Finset.sum_congr rfl
      intro e he
      rw [hy (c - e), hx e]
    _ = ∑ e ∈ ey,
          TaylorSeries.coefficientValue v (c - e) y' * TaylorSeries.coefficientValue v e x' := by
      symm
      apply Finset.sum_subset
      · simp [all]
      · intro e he hne
        have hz := TaylorSeries.coefficientValue_zero_of_not_mem v x' e (by simpa [ey] using hne)
        simp [hz]

end Hilbert16.ExponentialMonomial
