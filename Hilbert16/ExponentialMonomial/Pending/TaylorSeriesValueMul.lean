import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.TaylorTermValueMul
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

private lemma background_exp_add (τ σ : TaylorTerm m d) (v : TermValuation m d) :
    Complex.exp (∑ l, ((τ.background l + σ.background l : ℕ) : ℂ) * v.background l) =
      Complex.exp (∑ l, (τ.background l : ℂ) * v.background l) *
      Complex.exp (∑ l, (σ.background l : ℂ) * v.background l) := by
  rw [← Complex.exp_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  push_cast
  ring

private lemma rate_exp_add (τ σ : TaylorTerm m d) (v : TermValuation m d) :
    Complex.exp (-∑ l ∈ Finset.univ.filter (fun l : Fin m => d ≤ l.val),
        (((τ.rate l + σ.rate l : ℝ) : ℂ) * v.scale l)) =
      Complex.exp (-∑ l ∈ Finset.univ.filter (fun l : Fin m => d ≤ l.val),
        (τ.rate l : ℂ) * v.scale l) *
      Complex.exp (-∑ l ∈ Finset.univ.filter (fun l : Fin m => d ≤ l.val),
        (σ.rate l : ℂ) * v.scale l) := by
  rw [← Complex.exp_add]
  congr 1
  rw [← neg_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  push_cast
  ring

private theorem term_value_mul (v : TermValuation m d) (τ σ : TaylorTerm m d) :
    (τ.mul σ).value v = τ.value v * σ.value v := by
  dsimp [TaylorTerm.value, TaylorTerm.mul]
  rw [List.map_append, List.prod_append]
  rw [background_exp_add, rate_exp_add]
  ring

private theorem weight_add (Z : ℂ) (a b : ℝ) :
    TaylorSeries.weight Z (a + b) = TaylorSeries.weight Z a * TaylorSeries.weight Z b := by
  dsimp [TaylorSeries.weight]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem sum_map_mul_left {α : Type*} (c : ℂ) (l : List α) (f : α → ℂ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp [ih, mul_add]

private theorem series_value_append (v : TermValuation m d) (Z : ℂ) (x y : TaylorSeries m d) :
    TaylorSeries.value v Z (x ++ y) = TaylorSeries.value v Z x + TaylorSeries.value v Z y := by
  dsimp [TaylorSeries.value]
  rw [List.map_append, List.sum_append]

/-- Values of series are multiplicative.
Sketch: induction on `x`. `TaylorSeries.mul (p :: x) y` is
`y.map (fun q => (p.1 + q.1, p.2.mul q.2)) ++ TaylorSeries.mul x y`; use
`List.map_append`, `List.sum_append`, `List.map_map`, `TaylorTerm.value_mul`,
`weight Z (a + b) = weight Z a * weight Z b` (`Complex.exp_add` after
`push_cast; ring_nf`), `List.sum_map_mul_left` and `add_mul`. -/
theorem TaylorSeries.value_mul (v : TermValuation m d) (Z : ℂ) (x y : TaylorSeries m d) :
    TaylorSeries.value v Z (TaylorSeries.mul x y) =
      TaylorSeries.value v Z x * TaylorSeries.value v Z y := by
  induction x with
  | nil =>
    simp [TaylorSeries.value, TaylorSeries.mul]
  | cons p xs ih =>
    have hmul : TaylorSeries.mul (p :: xs) y =
        y.map (fun q => (p.1 + q.1, p.2.mul q.2)) ++ TaylorSeries.mul xs y := by
      rfl
    rw [hmul, series_value_append, ih]
    have hterm : TaylorSeries.value v Z (y.map fun q => (p.1 + q.1, p.2.mul q.2)) =
        (TaylorSeries.weight Z p.1 * p.2.value v) * TaylorSeries.value v Z y := by
      dsimp [TaylorSeries.value]
      have hmap : (y.map fun q => (p.1 + q.1, p.2.mul q.2)).map
          (fun r => TaylorSeries.weight Z r.1 * r.2.value v) =
        y.map fun q => (TaylorSeries.weight Z p.1 * p.2.value v) *
          (TaylorSeries.weight Z q.1 * q.2.value v) := by
        rw [List.map_map]
        simp only [Function.comp_def]
        congr 1
        funext q
        rw [weight_add, term_value_mul]
        ring
      rw [hmap, sum_map_mul_left]
    rw [hterm]
    have hval_cons : TaylorSeries.value v Z (p :: xs) =
        TaylorSeries.weight Z p.1 * p.2.value v + TaylorSeries.value v Z xs := by
      dsimp [TaylorSeries.value]
      rw [List.map_cons, List.sum_cons]
    rw [hval_cons]
    ring

end Hilbert16.ExponentialMonomial
