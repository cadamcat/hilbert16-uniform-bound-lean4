import Mathlib.Analysis.SpecialFunctions.Exp
import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
/-!
# Exact translation of exponential monomials

Two determinations of the same free path differ only through their dependent
backgrounds. Their exact triangular equations give the rate differences and
dependent-power reductions used in the downward translation of a monomial.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set
open scoped BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- A triangular coefficient row is exactly its strictly later part. -/
theorem triangular_sum (i : Fin m) (v : Fin m → ℂ) :
    (∑ l, (F.coefficient i l : ℂ) * v l) =
      ∑ l ∈ Finset.univ.filter (i < ·), (F.coefficient i l : ℂ) * v l := by
  classical
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro l _ hl
  have hli : l ≤ i := le_of_not_gt (by simpa using hl)
  simp [F.triangular i l hli]

/-- The finite numerical Taylor polynomial used in a rate translation. -/
def exponentialTaylor (N : ℕ) (z : ℂ) : ℂ :=
  ∑ p ∈ Finset.range N, z ^ p / (p.factorial : ℂ)

/-- A Taylor remainder bound with no smallness restriction on its argument.
Source: 04-calculus.tex:325–329,344–350. -/
theorem exponentialTaylor_remainder (N : ℕ) (z : ℂ) :
    ‖Complex.exp z - exponentialTaylor N z‖ ≤ ‖z‖ ^ N * Real.exp ‖z‖ :=
  Complex.norm_exp_sub_sum_le_norm_mul_exp z N

variable {Tag : Type} {b : Space n} {C : PacketCore Tag F n b}

/-- Finite formula sums evaluate as actual finite sums. -/
theorem formula_sum_eval (fs : List (PacketFormula C))
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map (fun f => f.eval v x)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simpa [PacketFormula.sum, PacketFormula.eval] using congrArg (f.eval v x + ·) ih

/-- The normalization formula has the exact current-scale exponential value.
Source: 04-calculus.tex:337–354. -/
theorem normalization_eval (sign : Bool) (j : Fin m) (ν : Space m)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.normalization sign j ν).eval v x =
      Complex.exp (∑ i, (ν i : ℂ) * Complex.exp (v (.logarithm sign j i) x)) := by
  simp [PacketFormula.normalization, PacketFormula.eval, formula_sum_eval,
    List.map_ofFn, List.sum_ofFn]

end Hilbert16.PacketCalculus
