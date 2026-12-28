import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Hilbert16.Preparation.Statements
/-!
# Definability of restricted analytic zero sets

A finite analytic system on the argument cube has the same zero set as the
sum of squares of its coordinates. Substituting a zero last coordinate into
the restricted graph of that scalar function makes the zero set definable.
-/

namespace Hilbert16.Preparation

open Set
open scoped BigOperators

/-- A finite analytic system restricted to the closed argument cube has a definable zero set. -/
theorem globallySubanalytic_restrictedZeroSet {n m : ℕ}
    (F : Space n → Space m)
    (hF : AnalyticOnNhd ℝ F (argumentCube n)) :
    GloballySubanalytic {x | x ∈ argumentCube n ∧ F x = 0} := by
  let g : Space n → ℝ := fun x => ∑ i : Fin m, (F x i) ^ 2
  have hg : AnalyticOnNhd ℝ g (argumentCube n) :=
    Finset.univ.analyticOnNhd_fun_sum fun i _ =>
      ((analyticOnNhd_pi_iff.mp hF) i).pow 2
  have hgzero (x : Space n) : g x = 0 ↔ F x = 0 := by
    simp only [g, Finset.sum_sq_eq_zero_iff, Finset.mem_univ, forall_const,
      funext_iff, Pi.zero_apply]
  let p : Fin (n + 1) → MvPolynomial (Fin n) ℝ :=
    Fin.snoc (fun i => MvPolynomial.X i) 0
  have hp (x : Space n) : (fun j => MvPolynomial.eval x (p j)) = Fin.snoc x 0 := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [p, Fin.snoc_last, map_zero]
    · simp only [p, Fin.snoc_castSucc, MvPolynomial.eval_X]
  convert (GloballySubanalytic.restrictedGraph g hg).polynomialPreimage p using 1
  ext x
  simp only [hp, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
  constructor
  · rintro ⟨hx, hzero⟩
    exact ⟨hx, ((hgzero x).mpr hzero).symm⟩
  · rintro ⟨hx, hzero⟩
    exact ⟨hx, (hgzero x).mp hzero.symm⟩

end Hilbert16.Preparation
