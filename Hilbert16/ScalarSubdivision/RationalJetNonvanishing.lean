import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.HasseDeriv
import Hilbert16.ScalarSubdivision.RationalJetNonvanishingGoal
/-! # Finite-jet nonvanishing for rational functions

A rational function with nonzero numerator polynomial of degree at most N
cannot have all its jets of order up to N vanish at any regular point of the
denominator. -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open scoped Polynomial Topology
open Filter

lemma contDiff_eval (P : Polynomial ℂ) (m : ℕ) : ContDiff ℂ m (fun w => P.eval w) := by
  induction P using Polynomial.induction_on' with
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact contDiff_const.mul (contDiff_id.pow n)
  | add f g hf hg =>
    simp only [Polynomial.eval_add]
    exact hf.add hg

lemma iteratedDeriv_eval (P : Polynomial ℂ) (m : ℕ) :
    iteratedDeriv m (fun w => P.eval w) = fun w => (Polynomial.derivative^[m] P).eval w := by
  induction m with
  | zero =>
    ext w
    simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    ext w
    rw [Polynomial.deriv, Function.iterate_succ_apply']

lemma polynomial_zero_of_coeff_zero {N : ℕ} (P : Polynomial ℂ)
    (hdeg : P.natDegree ≤ N) (hcoeff : ∀ k ≤ N, P.coeff k = 0) : P = 0 := by
  ext k
  rw [Polynomial.coeff_zero]
  by_cases hk : k ≤ N
  · exact hcoeff k hk
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (Nat.lt_of_not_ge hk))

theorem rational_jet_nonvanishing : RationalJetNonvanishingStatement := by
  intro N P Q z hdeg hP hQ
  by_contra! h
  set f : ℂ → ℂ := fun w => P.eval w / Q.eval w
  set g : ℂ → ℂ := fun w => Q.eval w
  have hQ_cont : Continuous g := (contDiff_eval Q 0).continuous
  have hQ_ev : ∀ᶠ w in 𝓝 z, Q.eval w ≠ 0 := hQ_cont.continuousAt.eventually_ne hQ
  have h_eq : (fun w => P.eval w) =ᶠ[𝓝 z] f * g := by
    filter_upwards [hQ_ev] with w hw
    dsimp [f, g]
    rw [div_mul_cancel₀ (P.eval w) hw]
  have h_jet_P (m : ℕ) (hm : m ≤ N) : iteratedDeriv m (fun w => P.eval w) z = 0 := by
    have h_eq_deriv : iteratedDeriv m (fun w => P.eval w) z = iteratedDeriv m (f * g) z :=
      (h_eq.iteratedDeriv m).self_of_nhds
    rw [h_eq_deriv]
    have hf_diff : ContDiffAt ℂ m f z :=
      ((contDiff_eval P m).contDiffAt).div ((contDiff_eval Q m).contDiffAt) hQ
    have hg_diff : ContDiffAt ℂ m g z :=
      (contDiff_eval Q m).contDiffAt
    rw [iteratedDeriv_mul hf_diff hg_diff]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    have hi_le : i ≤ N := (Nat.lt_succ_iff.mp hi).trans hm
    have hi_mem : i ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le)
    have hfi : iteratedDeriv i f z = 0 := h i hi_mem
    rw [hfi, mul_zero, zero_mul]
  have h_taylor_coeff (m : ℕ) (hm : m ≤ N) : (Polynomial.taylor z P).coeff m = 0 := by
    rw [Polynomial.taylor_coeff]
    have h_deriv_m : (Polynomial.derivative^[m] P).eval z = 0 := by
      have h_it := iteratedDeriv_eval P m
      have h_at := congr_fun h_it z
      rw [← h_at]
      exact h_jet_P m hm
    have h_fact := congr_fun (Polynomial.factorial_smul_hasseDeriv (R := ℂ) (k := m)) P
    dsimp at h_fact
    rw [← h_fact, Polynomial.eval_smul, nsmul_eq_mul] at h_deriv_m
    have h_fact_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    exact (mul_eq_zero.mp h_deriv_m).resolve_left h_fact_ne
  have hT_deg : (Polynomial.taylor z P).natDegree ≤ N := by
    rw [Polynomial.natDegree_taylor]
    exact hdeg
  have hT_zero : Polynomial.taylor z P = 0 :=
    polynomial_zero_of_coeff_zero (Polynomial.taylor z P) hT_deg h_taylor_coeff
  rw [Polynomial.taylor_eq_zero] at hT_zero
  exact hP hT_zero

#print axioms rational_jet_nonvanishing

end Hilbert16.ScalarSubdivision
