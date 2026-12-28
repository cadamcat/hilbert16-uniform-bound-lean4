import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinableTuples
/-! # Rational operations and extension of definable functions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

variable {n : ℕ} {B : Set (Space n)} {f g : Space n → ℝ}

theorem globallySubanalyticOn_mul (hf : GloballySubanalyticOn B f)
    (hg : GloballySubanalyticOn B g) :
    GloballySubanalyticOn B (fun x => f x * g x) := by
  have h := globallySubanalyticOn_polynomial_operation (globallySubanalyticOn_domain hf)
    ![f, g] (fun j => by fin_cases j <;> assumption)
    (MvPolynomial.X 0 * MvPolynomial.X 1)
  simpa using h

theorem globallySubanalyticOn_inv (hf : GloballySubanalyticOn B f) :
    GloballySubanalyticOn B (fun x => (f x)⁻¹) := by
  have hinv : GloballySubanalyticOn (univ : Set (Space 1)) (fun x => (x 0)⁻¹) := by
    have h := globallySubanalytic_union
      (globallySubanalytic_polynomial_eq
        (MvPolynomial.X 0 * MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) ℝ))
      ((globallySubanalytic_polynomial_eq (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ)).inter
        (globallySubanalytic_polynomial_eq (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)))
    unfold GloballySubanalyticOn
    convert h using 1
    ext q
    simp only [mem_setOf_eq, mem_univ, true_and, Fin.init, Fin.val_zero, Fin.last,
      mem_union, mem_inter_iff, map_sub, map_mul, map_one, MvPolynomial.eval_X, sub_eq_zero]
    change q 1 = (q 0)⁻¹ ↔ q 0 * q 1 = 1 ∨ q 0 = 0 ∧ q 1 = 0
    constructor
    · intro hq
      by_cases hz : q 0 = 0
      · right
        exact ⟨hz, by simpa [hz] using hq⟩
      · left
        rw [hq, mul_inv_cancel₀ hz]
    · rintro (hq | ⟨hz, hq⟩)
      · have hz : q 0 ≠ 0 := by intro hz; simp [hz] at hq
        apply mul_left_cancel₀ hz
        rw [hq, mul_inv_cancel₀ hz]
      · simp [hz, hq]
  have h := globallySubanalyticOn_comp_tuple (globallySubanalyticOn_domain hf)
    (fun _ : Fin 1 => f) (fun _ => hf) hinv
  simpa using h

theorem globallySubanalyticOn_div (hf : GloballySubanalyticOn B f)
    (hg : GloballySubanalyticOn B g) :
    GloballySubanalyticOn B (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using globallySubanalyticOn_mul hf (globallySubanalyticOn_inv hg)

theorem globallySubanalyticOn_indicator (hf : GloballySubanalyticOn B f) :
    GloballySubanalyticOn univ (B.indicator f) := by
  classical
  have hB := globallySubanalyticOn_domain hf
  have hbase := hB.polynomialPreimage (fun i => MvPolynomial.X i.castSucc)
  simp only [MvPolynomial.eval_X] at hbase
  have hzero := globallySubanalytic_polynomial_eq (MvPolynomial.X (Fin.last n) :
    MvPolynomial (Fin (n + 1)) ℝ)
  have h := globallySubanalytic_union hf (hbase.compl.inter hzero)
  unfold GloballySubanalyticOn
  convert h using 1
  ext q
  simp only [mem_setOf_eq, mem_univ, true_and, mem_union, mem_inter_iff, mem_compl_iff]
  change (q (Fin.last n) = B.indicator f (Fin.init q)) ↔
    (Fin.init q ∈ B ∧ q (Fin.last n) = f (Fin.init q)) ∨
      (Fin.init q ∉ B ∧ MvPolynomial.eval q (MvPolynomial.X (Fin.last n)) = 0)
  by_cases hb : Fin.init q ∈ B <;> simp [hb]

#print axioms globallySubanalyticOn_div
#print axioms globallySubanalyticOn_indicator

end Hilbert16.ScalarSubdivision
