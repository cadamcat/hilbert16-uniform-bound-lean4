import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
/-!
# Algebra of Taylor values
-/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d : ℕ}

private theorem filter_lt_cons_keep (M : ℝ) (p : ℝ × TaylorTerm m d) (x : TaylorSeries m d)
    (h : p.1 < M) :
    (p :: x).filter (fun q => decide (q.1 < M)) = p :: x.filter (fun q => decide (q.1 < M)) := by
  rw [List.filter_cons, decide_eq_true h]
  rfl

private theorem filter_lt_cons_drop (M : ℝ) (p : ℝ × TaylorTerm m d) (x : TaylorSeries m d)
    (h : ¬ p.1 < M) :
    (p :: x).filter (fun q => decide (q.1 < M)) = x.filter (fun q => decide (q.1 < M)) := by
  rw [List.filter_cons, decide_eq_false h]
  rfl

private theorem filter_nlt_cons_keep (M : ℝ) (p : ℝ × TaylorTerm m d) (x : TaylorSeries m d)
    (h : ¬ p.1 < M) :
    (p :: x).filter (fun q => decide ¬ (q.1 < M)) = p :: x.filter (fun q => decide ¬ (q.1 < M)) := by
  rw [List.filter_cons, decide_eq_true h]
  rfl

private theorem filter_nlt_cons_drop (M : ℝ) (p : ℝ × TaylorTerm m d) (x : TaylorSeries m d)
    (h : p.1 < M) :
    (p :: x).filter (fun q => decide ¬ (q.1 < M)) = x.filter (fun q => decide ¬ (q.1 < M)) := by
  rw [List.filter_cons, decide_eq_false (fun hn => hn h)]
  rfl

private theorem value_cons (v : TermValuation m d) (Z : ℂ) (p : ℝ × TaylorTerm m d)
    (x : TaylorSeries m d) :
    TaylorSeries.value v Z (p :: x) = TaylorSeries.weight Z p.1 * p.2.value v + TaylorSeries.value v Z x := by
  simp only [TaylorSeries.value, List.map_cons, List.sum_cons]

/-- Splitting at a cutoff splits the value.
Sketch: induction on `x`, splitting on `p.1 < M` with `List.filter_cons`
and `decide`; the kept and the discarded entries reassemble the sum
(`add_comm`, `add_left_comm`). -/
theorem TaylorSeries.value_truncate_add (v : TermValuation m d) (Z : ℂ) (M : ℝ)
    (x : TaylorSeries m d) :
    TaylorSeries.value v Z (TaylorSeries.truncate M x) +
      TaylorSeries.value v Z (x.filter fun p => decide ¬ (p.1 < M)) =
      TaylorSeries.value v Z x := by
  induction x with
  | nil =>
    simp only [TaylorSeries.value, TaylorSeries.truncate, List.filter_nil, List.map_nil,
      List.sum_nil, add_zero]
  | cons p x ih =>
    by_cases h : p.1 < M
    · change TaylorSeries.value v Z ((p :: x).filter fun q => decide (q.1 < M)) +
          TaylorSeries.value v Z ((p :: x).filter fun q => decide ¬ (q.1 < M)) =
        TaylorSeries.value v Z (p :: x)
      rw [filter_lt_cons_keep M p x h, filter_nlt_cons_drop M p x h,
        value_cons, value_cons, add_assoc]
      congr 1
    · change TaylorSeries.value v Z ((p :: x).filter fun q => decide (q.1 < M)) +
          TaylorSeries.value v Z ((p :: x).filter fun q => decide ¬ (q.1 < M)) =
        TaylorSeries.value v Z (p :: x)
      rw [filter_lt_cons_drop M p x h, filter_nlt_cons_keep M p x h,
        value_cons, value_cons, add_left_comm]
      congr 1

end Hilbert16.ExponentialMonomial
