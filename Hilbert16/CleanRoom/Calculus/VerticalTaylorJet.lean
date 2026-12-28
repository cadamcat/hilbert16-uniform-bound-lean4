import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Pending.BackgroundImaginarySlope
import Hilbert16.CleanRoom.Calculus.VerticalFreeJets
/-! # The initial jets of the vertical Taylor candidate -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint
open scoped ContDiff

/-- The order-`a` vertical jet of the specified real Taylor polynomial
is the order-`a` real jet with the signed imaginary factor.
Source: `04-calculus.tex:825–839,856–869`. -/
theorem realTaylor_signedJet (N a : ℕ) (order : a ≤ N)
    (f : ℝ → ℂ) (u s : ℝ) :
    realJet a (fun v => realTaylor N f u (s * v)) 0 =
      (Complex.I * (s : ℂ)) ^ a * realJet a f u := by
  let c : ℕ → ℂ := fun b => (Complex.I * (s : ℂ)) ^ b * realJet b f u
  have write (v : ℝ) : realTaylor N f u (s * v) =
      ∑ b ∈ Finset.range (N + 1), (v ^ b / (b.factorial : ℝ)) • c b := by
    unfold realTaylor
    apply Finset.sum_congr rfl
    intro b hb
    simp only [c, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow, ← mul_assoc, mul_pow, div_eq_mul_inv,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    ring
  have derivative (b : ℕ) :
      iteratedDeriv a (fun v : ℝ => (v ^ b / (b.factorial : ℝ)) • c b) 0 =
      (iteratedDeriv a (fun v : ℝ => v ^ b) 0 / (b.factorial : ℝ)) • c b := by
    rw [iteratedDeriv_smul_const (by fun_prop), iteratedDeriv_div_const]
  conv_lhs =>
    rw [show (fun v => realTaylor N f u (s * v)) =
      (fun v : ℝ => ∑ b ∈ Finset.range (N + 1), (v ^ b / (b.factorial : ℝ)) • c b) from funext write]
    rw [realJet, ← iteratedDeriv_eq_iterate, iteratedDeriv_fun_sum (by intro b hb; fun_prop)]
  simp_rw [derivative]
  rw [Finset.sum_eq_single a]
  · have hfac : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
    simp [iteratedDeriv_pow, Nat.descFactorial_self, div_self hfac, c]
  · intro b hb different
    have root : iteratedDeriv a (fun v : ℝ => v ^ b) 0 = 0 := by
      rw [iteratedDeriv_pow]
      rcases lt_or_gt_of_ne different with less | greater
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr less]
      · simp [Nat.ne_of_gt (Nat.sub_pos_of_lt greater)]
    simp [root]
  · simp [order]

#print axioms realTaylor_signedJet

end Hilbert16.CleanRoom
