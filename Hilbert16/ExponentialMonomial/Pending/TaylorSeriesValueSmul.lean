import Hilbert16.Blueprint.Systems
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

/-- Scalar multiples.
Sketch: induction on `x`; `TaylorTerm.smul` multiplies the coefficient, so
`(p.2.smul c).value v = c * p.2.value v` by unfolding and `ring`. -/
theorem TaylorSeries.value_smul (v : TermValuation m d) (Z : ℂ) (c : ℂ) (x : TaylorSeries m d) :
    TaylorSeries.value v Z (TaylorSeries.smul c x) = c * TaylorSeries.value v Z x := by
  have hterm (p : ℝ × TaylorTerm m d) :
      TaylorSeries.weight Z p.1 * (TaylorTerm.smul c p.2).value v =
        c * (TaylorSeries.weight Z p.1 * p.2.value v) := by
    simp only [TaylorTerm.smul, TaylorTerm.value]
    ring
  induction x with
  | nil => simp [TaylorSeries.value, TaylorSeries.smul]
  | cons p x ih =>
      simp only [TaylorSeries.value, TaylorSeries.smul, List.map_map,
        Function.comp_def, List.map_cons, List.sum_cons]
      rw [hterm p]
      have ih' :
          (x.map fun p => TaylorSeries.weight Z p.1 * (TaylorTerm.smul c p.2).value v).sum =
            c * (x.map fun p => TaylorSeries.weight Z p.1 * p.2.value v).sum := by
        simpa only [TaylorSeries.value, TaylorSeries.smul, List.map_map,
          Function.comp_def] using ih
      rw [ih']
      ring

end Hilbert16.ExponentialMonomial
