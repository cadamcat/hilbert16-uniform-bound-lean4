import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeaf
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Shift
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.Retest.PrefixSupport
/-! # The analytic identity inside a given unit

A positive expression which evaluates to one on the whole room
can still incur a denominator in the scan of the finite operations.
The charge persists in a relative correction to an earlier width.
Source: `05-elimination.tex:49–58,283–317,451–462`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.OpeningCharge

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

def cancel (δ : Space m) : PacketFormula d n m k :=
  .mul (.analytic 1 (fun z => z 0) univ (fun _ => .monomial δ)) (.monomial (-δ))

theorem cancel_value (δ : Space m) (base : Fin d → Space (n + k) → ℝ)
    (scale : Space (n + k) → Space m) :
    (cancel δ).eval base scale = fun _ => 1 := by
  funext x
  simp only [cancel, PacketFormula.eval, Complex.ofReal_re, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib, neg_neg, Real.exp_neg]
  exact inv_mul_cancel₀ (Real.exp_ne_zero _)

def δ : Space 2 := ![1, 0]
def γ : Space 2 := ![0, 1]

theorem orders : 0 < exponentOfCoordinates 2 δ ∧ 0 < exponentOfCoordinates 2 γ ∧
    exponentOfCoordinates 2 (-δ + γ) < 0 := by
  rw [← exponentOfCoordinates_zero 2]
  refine ⟨exponentOfCoordinates_lt_of_first_difference _ _ 0 (fun i hi =>
    (Fin.not_lt_zero i hi).elim) (by simp [δ]), ?_, ?_⟩
  · apply exponentOfCoordinates_lt_of_first_difference _ _ 1
    · intro i hi
      have : i = 0 := by omega
      simp [this, γ]
    · simp [γ]
  · exact exponentOfCoordinates_lt_of_first_difference _ _ 0
      (fun i hi => (Fin.not_lt_zero i hi).elim) (by simp [δ, γ])

theorem unit_term (ps : List Instruction) :
    -δ ∈ ((cancel δ : PacketFormula d n 2 k).exposed ps).exponents ∧
      exponentOfCoordinates 2 (-δ) < 0 := by
  refine ⟨?_, ?_⟩
  · simp [cancel, PacketFormula.exposed, PacketFormula.expose, PacketFormula.exponents,
      PacketFormula.products, PacketFormula.joinTerm]
  · rw [negate_order]
    exact neg_neg_of_pos orders.1

theorem unit_fails (S : ℕ → ℝ) (large : Tendsto S atTop atTop) :
    ¬ Factors.moderate δ (fun i => ![Real.exp (S i), S i])
      (fun i => Real.exp (-S i)) := by
  rintro ⟨N, ev⟩
  obtain ⟨i, hi, big⟩ := (ev.and (large.eventually (eventually_gt_atTop (4 * (N + 1 : ℝ))))).exists
  have low := hi.1
  simp only [δ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← Real.exp_nat_mul, Real.exp_le_exp] at low
  have h := Real.add_one_le_exp (S i / 2)
  have split : Real.exp (S i) = Real.exp (S i / 2) * Real.exp (S i / 2) := by
    rw [← Real.exp_add, add_halves]
  rw [split] at low
  nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ S i / 2) (by linarith :
    S i / 2 ≤ Real.exp (S i / 2))]

#print axioms cancel_value
#print axioms unit_term
#print axioms unit_fails

end Hilbert16.CleanRoom.OpeningCharge
