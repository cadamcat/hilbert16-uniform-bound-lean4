import Mathlib.Algebra.MvPolynomial.Rename
import Hilbert16.Preparation.Statements
/-! # Polynomial regions and graphs in scalar subdivision -/

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

theorem globallySubanalytic_union {n : ℕ} {S T : Set (Space n)}
    (hS : GloballySubanalytic S) (hT : GloballySubanalytic T) :
    GloballySubanalytic (S ∪ T) := by
  classical
  have h : S ∪ T = (Sᶜ ∩ Tᶜ)ᶜ := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [h]
  exact (hS.compl.inter hT.compl).compl

theorem globallySubanalytic_polynomial_ne {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) :
    GloballySubanalytic {x : Space n | MvPolynomial.eval x p ≠ 0} := by
  have h := globallySubanalytic_union (GloballySubanalytic.polynomial p)
    (GloballySubanalytic.polynomial (-p))
  have heq : {x : Space n | MvPolynomial.eval x p ≠ 0} =
      {x | 0 < MvPolynomial.eval x p} ∪ {x | 0 < MvPolynomial.eval x (-p)} := by
    ext x
    simp only [mem_union, mem_setOf_eq, map_neg, neg_pos]
    exact ne_comm.trans (ne_iff_lt_or_gt (a := (0 : ℝ)))
  rw [heq]
  exact h

theorem globallySubanalytic_polynomial_eq {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) :
    GloballySubanalytic {x : Space n | MvPolynomial.eval x p = 0} := by
  convert (globallySubanalytic_polynomial_ne p).compl using 1
  ext x
  simp

theorem globallySubanalytic_polynomialGraphOn {n : ℕ} {S : Set (Space n)}
    (hS : GloballySubanalytic S) (p : MvPolynomial (Fin n) ℝ) :
    GloballySubanalyticOn S (fun x => MvPolynomial.eval x p) := by
  have hbase : GloballySubanalytic {z : Space (n + 1) | Fin.init z ∈ S} := by
    change GloballySubanalytic {z : Space (n + 1) |
      (fun i : Fin n => z i.castSucc) ∈ S}
    simpa only [MvPolynomial.eval_X] using
      hS.polynomialPreimage (fun i => MvPolynomial.X i.castSucc)
  have hgraph := globallySubanalytic_polynomial_eq
    (MvPolynomial.X (Fin.last n) - MvPolynomial.rename Fin.castSucc p)
  change GloballySubanalytic _
  have heq : {z : Space (n + 1) |
      Fin.init z ∈ S ∧ z (Fin.last n) = MvPolynomial.eval (Fin.init z) p} =
      {z : Space (n + 1) | Fin.init z ∈ S} ∩
      {x | MvPolynomial.eval x
        (MvPolynomial.X (Fin.last n) - MvPolynomial.rename Fin.castSucc p) = 0} := by
    ext z
    simp only [mem_inter_iff, mem_setOf_eq, map_sub, MvPolynomial.eval_X,
      MvPolynomial.eval_rename, Function.comp_def, sub_eq_zero]
    rfl
  rw [heq]
  exact hbase.inter hgraph

end Hilbert16.ScalarSubdivision
