import Hilbert16.Blueprint.Controls
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.LineDerivatives
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
/-!
# Derivatives of the vertical Taylor polynomials of backgrounds
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

theorem realTaylor_eq (N : ℕ) (ref : ℝ → ℂ) (u : ℝ) :
    realTaylor N ref u = fun v => ∑ h ∈ Finset.range (N + 1),
      (Complex.I ^ h / (h.factorial : ℂ) * realJet h ref u) * ((v ^ h : ℝ) : ℂ) := by
  funext v
  unfold realTaylor
  refine Finset.sum_congr rfl fun h _ => ?_
  push_cast
  ring

theorem iteratedDeriv_ofReal_pow (h r : ℕ) (v : ℝ) :
    iteratedDeriv r (fun v : ℝ => ((v ^ h : ℝ) : ℂ)) v =
      ((h.descFactorial r * v ^ (h - r) : ℝ) : ℂ) := by
  rw [iteratedDeriv_ofReal (f := fun v : ℝ => v ^ h) (fun n => contDiff_id.pow h)]
  congr 1
  exact iteratedDeriv_pow h r

theorem realJet_realTaylor (N : ℕ) (ref : ℝ → ℂ) (u : ℝ) (r : ℕ) (v : ℝ) :
    realJet r (realTaylor N ref u) v = ∑ h ∈ Finset.range (N + 1),
      (Complex.I ^ h / (h.factorial : ℂ) * realJet h ref u) *
        ((h.descFactorial r * v ^ (h - r) : ℝ) : ℂ) := by
  rw [realJet_eq_iteratedDeriv, realTaylor_eq]
  have hcd : ∀ h : ℕ, ContDiff ℝ r (fun v : ℝ => ((v ^ h : ℝ) : ℂ)) := fun h =>
    Complex.ofRealCLM.contDiff.comp (contDiff_id.pow h)
  rw [iteratedDeriv_fun_sum (f := fun h (v : ℝ) =>
      (Complex.I ^ h / (h.factorial : ℂ) * realJet h ref u) * ((v ^ h : ℝ) : ℂ))
    (fun h _ => (contDiff_const.mul (hcd h)).contDiffAt)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [iteratedDeriv_const_mul _ (hcd h).contDiffAt, iteratedDeriv_ofReal_pow]

/-- A bound for the derivatives of the Taylor polynomial on `|v| ≤ 1`. -/
theorem norm_realJet_realTaylor_le (N : ℕ) (ref : ℝ → ℂ) (u : ℝ) (r : ℕ) {v : ℝ}
    (hv : |v| ≤ 1) {C : ℝ} (hC : ∀ h, h ≤ N → ‖realJet h ref u‖ ≤ C) :
    ‖realJet r (realTaylor N ref u) v‖ ≤ (N + 1) * C := by
  rw [realJet_realTaylor]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Nat.zero_le _))
  have hterm : ∀ h ∈ Finset.range (N + 1),
      ‖(Complex.I ^ h / (h.factorial : ℂ) * realJet h ref u) *
        ((h.descFactorial r * v ^ (h - r) : ℝ) : ℂ)‖ ≤ C := by
    intro h hh
    have hh' : h ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hh)
    rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow]
    have h1 : |(h.descFactorial r : ℝ)| ≤ h.factorial := by
      rw [Nat.abs_cast]
      have : h.descFactorial r ≤ h.factorial := by
        rcases le_or_gt r h with hrh | hrh
        · have := Nat.factorial_mul_descFactorial hrh
          have hpos : 1 ≤ (h - r).factorial := Nat.factorial_pos _
          nlinarith
        · rw [Nat.descFactorial_eq_zero_iff_lt.2 hrh]; exact Nat.zero_le _
      exact_mod_cast this
    have h2 : |v| ^ (h - r) ≤ 1 := pow_le_one₀ (abs_nonneg _) hv
    have hf : (0 : ℝ) < h.factorial := by exact_mod_cast Nat.factorial_pos h
    have h3 : |(h.descFactorial r : ℝ)| * |v| ^ (h - r) ≤ h.factorial := by
      calc |(h.descFactorial r : ℝ)| * |v| ^ (h - r) ≤ h.factorial * 1 :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = h.factorial := mul_one _
    calc 1 / (h.factorial : ℝ) * ‖realJet h ref u‖ * (|(h.descFactorial r : ℝ)| * |v| ^ (h - r))
        ≤ 1 / (h.factorial : ℝ) * C * h.factorial := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (hC h hh') (by positivity)) h3
            (by positivity) (by positivity)
      _ = C := by field_simp
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  simp

/-- The first derivative of the Taylor polynomial at `0` is `I` times the
first real jet. -/
theorem deriv_realTaylor_zero (N : ℕ) (hN : 1 ≤ N) (ref : ℝ → ℂ) (u : ℝ) :
    realJet 1 (realTaylor N ref u) 0 = Complex.I * realJet 1 ref u := by
  rw [realJet_realTaylor, Finset.sum_eq_single 1]
  · simp
  · intro h _ hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : h = 0 := by omega
      subst this; simp
    · have : h - 1 ≠ 0 := by omega
      simp [zero_pow this]
  · intro h; exfalso; apply h; simp; omega

/-- The value of the Taylor polynomial at `0`. -/
theorem realTaylor_zero (N : ℕ) (ref : ℝ → ℂ) (u : ℝ) : realTaylor N ref u 0 = ref u := by
  unfold realTaylor
  rw [Finset.sum_eq_single 0]
  · simp [realJet]
  · intro h _ hne; simp [zero_pow hne]
  · intro h; exfalso; apply h; simp

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
