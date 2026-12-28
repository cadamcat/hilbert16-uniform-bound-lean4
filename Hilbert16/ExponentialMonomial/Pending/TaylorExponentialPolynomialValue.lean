import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueAppend
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueMul
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueOne
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueSmul
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.TaylorPolynomialSeries
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.ExponentialTranslation
/-! # Values of the complete exponential polynomial -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.PacketCalculus

private theorem TaylorSeries.fullPower_value_aux {m d : ℕ}
    (v : TermValuation m d) (Z : ℂ) (x : TaylorSeries m d) (n : ℕ) :
    TaylorSeries.value v Z (TaylorSeries.fullPower x n) =
      TaylorSeries.value v Z x ^ n := by
  induction n with
  | zero => simp [TaylorSeries.fullPower, TaylorSeries.value_one]
  | succ n ih =>
      change TaylorSeries.value v Z
          (TaylorSeries.mul (TaylorSeries.fullPower x n) x) = _
      rw [TaylorSeries.value_mul, ih, pow_succ]

private theorem TaylorSeries.value_flatMap {m d : ℕ} {α : Type*}
    (v : TermValuation m d) (Z : ℂ) (xs : List α)
    (f : α → TaylorSeries m d) :
    TaylorSeries.value v Z (xs.flatMap f) =
      (xs.map fun a => TaylorSeries.value v Z (f a)).sum := by
  induction xs with
  | nil => simp [TaylorSeries.value]
  | cons a xs ih =>
      rw [List.flatMap_cons, TaylorSeries.value_append, List.map_cons,
        List.sum_cons, ih]

private theorem range_list_sum (N : ℕ) (f : ℕ → ℂ) :
    ((List.range N).map f).sum = ∑ n ∈ Finset.range N, f n := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [List.range_succ, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton, ih, Finset.sum_range_succ]

private theorem TaylorSeries.value_smul_fullPower_sum {m d : ℕ}
    (v : TermValuation m d) (Z : ℂ) (x : TaylorSeries m d) (ns : List ℕ) :
    (ns.map fun n => TaylorSeries.value v Z
        (TaylorSeries.smul ((Nat.factorial n : ℂ)⁻¹) (TaylorSeries.fullPower x n))).sum =
      (ns.map fun n => TaylorSeries.value v Z x ^ n / (n.factorial : ℂ)).sum := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [TaylorSeries.value_smul, TaylorSeries.fullPower_value_aux, ih]
      simp only [div_eq_mul_inv]
      ring

/-- Distribute the value through the original range, flatMap and scalar
multiples, use fullPower_value, then convert the range sum to exponentialTaylor.
The analytic polynomial keeps precisely the degrees n < N, including N = 0.
Source: 04-calculus.tex:299–313,325–346. -/
theorem TaylorSeries.exponentialPolynomial_value {m d : ℕ}
    (v : TermValuation m d) (Z : ℂ) (N : ℕ) (x : TaylorSeries m d) :
    TaylorSeries.value v Z (TaylorSeries.exponentialPolynomial N x) =
      exponentialTaylor N (TaylorSeries.value v Z x) := by
  change TaylorSeries.value v Z ((List.range N).flatMap fun n =>
    TaylorSeries.smul ((Nat.factorial n : ℂ)⁻¹) (TaylorSeries.fullPower x n)) = _
  rw [TaylorSeries.value_flatMap]
  calc
    ((List.range N).map fun n =>
        TaylorSeries.value v Z
          (TaylorSeries.smul ((Nat.factorial n : ℂ)⁻¹)
            (TaylorSeries.fullPower x n))).sum =
        ((List.range N).map fun n =>
          TaylorSeries.value v Z x ^ n / (n.factorial : ℂ)).sum :=
            TaylorSeries.value_smul_fullPower_sum v Z x (List.range N)
    _ = ∑ n ∈ Finset.range N,
        TaylorSeries.value v Z x ^ n / (n.factorial : ℂ) := range_list_sum N _
    _ = exponentialTaylor N (TaylorSeries.value v Z x) := by
      simp [exponentialTaylor]

end Hilbert16.ExponentialMonomial
