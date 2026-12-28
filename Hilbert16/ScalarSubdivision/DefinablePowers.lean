import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableTuples
/-! # Absolute values and positive algebraic roots of definable functions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

variable {n : ℕ} {B : Set (Space n)} {f : Space n → ℝ}

theorem globallySubanalyticOn_abs (hf : GloballySubanalyticOn B f) :
    GloballySubanalyticOn B (fun x => |f x|) := by
  have habs : GloballySubanalyticOn (univ : Set (Space 1)) (fun x => |x 0|) := by
    have h := (GloballySubanalytic.polynomial
      (-MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)).compl.inter
      (globallySubanalytic_polynomial_eq (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2))
    unfold GloballySubanalyticOn
    convert h using 1
    ext q
    simp only [mem_setOf_eq, mem_univ, true_and, mem_inter_iff, mem_compl_iff,
      map_neg, neg_pos, not_lt, map_sub, map_pow, MvPolynomial.eval_X, sub_eq_zero]
    change q 1 = |q 0| ↔ 0 ≤ q 1 ∧ q 1 ^ 2 = q 0 ^ 2
    constructor
    · intro hq
      rw [hq]
      exact ⟨abs_nonneg _, sq_abs _⟩
    · rintro ⟨hy, heq⟩
      exact (sq_eq_sq₀ hy (abs_nonneg (q 0))).mp (by simpa only [sq_abs] using heq)
  have h := globallySubanalyticOn_comp_tuple (globallySubanalyticOn_domain hf)
    (fun _ : Fin 1 => f) (fun _ => hf) habs
  simpa using h

/-- A nonnegative algebraic root is definable, including its value at zero. -/
theorem globallySubanalyticOn_rpow_inv_nat (m : ℕ) (hm : m ≠ 0)
    (hf : GloballySubanalyticOn B f) (hpos : ∀ x ∈ B, 0 ≤ f x) :
    GloballySubanalyticOn B (fun x => Real.rpow (f x) ((m : ℝ)⁻¹)) := by
  have hroot : GloballySubanalyticOn {x : Space 1 | 0 ≤ x 0}
      (fun x => Real.rpow (x 0) ((m : ℝ)⁻¹)) := by
    have h := (GloballySubanalytic.polynomial
      (-MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ)).compl.inter
      ((GloballySubanalytic.polynomial (-MvPolynomial.X 1)).compl.inter
        (globallySubanalytic_polynomial_eq (MvPolynomial.X 1 ^ m - MvPolynomial.X 0)))
    unfold GloballySubanalyticOn
    convert h using 1
    ext q
    simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff,
      map_neg, neg_pos, not_lt, map_sub, map_pow, MvPolynomial.eval_X, sub_eq_zero]
    change (0 ≤ q 0 ∧ q 1 = Real.rpow (q 0) ((m : ℝ)⁻¹)) ↔
      0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 1 ^ m = q 0
    apply and_congr_right
    intro hx
    constructor
    · intro hq
      rw [hq]
      exact ⟨Real.rpow_nonneg hx _, Real.rpow_inv_natCast_pow hx hm⟩
    · rintro ⟨hy, heq⟩
      apply (pow_left_inj₀ hy (Real.rpow_nonneg hx _) hm).mp
      rw [heq, Real.rpow_inv_natCast_pow hx hm]
  have h := globallySubanalyticOn_comp_tuple (globallySubanalyticOn_domain hf)
    (fun _ : Fin 1 => f) (fun _ => hf) hroot
  have h' := globallySubanalyticOn_mono h (globallySubanalyticOn_domain hf)
    (fun x hx => ⟨hx, hpos x hx⟩)
  simpa using h'

theorem globallySubanalyticOn_sqrt (hf : GloballySubanalyticOn B f)
    (hpos : ∀ x ∈ B, 0 ≤ f x) :
    GloballySubanalyticOn B (fun x => Real.sqrt (f x)) := by
  simpa only [Real.sqrt_eq_rpow, Real.rpow_eq_pow, one_div, Nat.cast_ofNat] using
    globallySubanalyticOn_rpow_inv_nat 2 (by decide) hf hpos

#print axioms globallySubanalyticOn_abs
#print axioms globallySubanalyticOn_rpow_inv_nat

end Hilbert16.ScalarSubdivision
