import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealTower
/-!
# Elementary comparisons of iterated exponentials

Polynomials are eventually dominated by the exponential, and the levels
`exp^[n] (2 f)` are dominated, with any fixed polynomial loss, by the
exponential of `exp^[n] (f / 2)`.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Set Filter
open scoped Topology

theorem exp_iter_ge (x : ℝ) (n : ℕ) : x ≤ (Real.exp^[n]) x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Real.add_one_le_exp _).trans' (by linarith))

theorem eventually_poly_le_exp (C : ℝ) (P : ℕ) : ∀ᶠ y in atTop, C * (1 + y) ^ P ≤ Real.exp y := by
  have h1 : Tendsto (fun y : ℝ => (1 + y) ^ P * Real.exp (-(1 + y))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero P).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h2 := h1.const_mul (|C| * Real.exp 1 + 1)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 0] with y hy hy0
  have hpos : 0 ≤ (1 + y) ^ P := by positivity
  have e1 : Real.exp (-(1 + y)) = Real.exp (-1) * Real.exp (-y) := by
    rw [← Real.exp_add]; ring_nf
  have hexp : 0 < Real.exp y := Real.exp_pos y
  have key : (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) ≤ Real.exp y := by
    have := hy
    rw [e1] at this
    have h3 : Real.exp (-y) = (Real.exp y)⁻¹ := Real.exp_neg y
    rw [h3] at this
    have : (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * (Real.exp (-1) * (Real.exp y)⁻¹)) * Real.exp y ≤
        1 * Real.exp y := mul_le_mul_of_nonneg_right this.le hexp.le
    rw [show (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * (Real.exp (-1) * (Real.exp y)⁻¹)) *
        Real.exp y = (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) by
      field_simp] at this
    linarith
  have h4 : C * (1 + y) ^ P ≤ |C| * (1 + y) ^ P := mul_le_mul_of_nonneg_right (le_abs_self C) hpos
  have h5 : |C| * (1 + y) ^ P = (|C| * Real.exp 1) * ((1 + y) ^ P * Real.exp (-1)) := by
    rw [show |C| * Real.exp 1 * ((1 + y) ^ P * Real.exp (-1)) =
      |C| * (1 + y) ^ P * (Real.exp 1 * Real.exp (-1)) by ring, ← Real.exp_add]; simp
  have h6 : (|C| * Real.exp 1) * ((1 + y) ^ P * Real.exp (-1)) ≤
      (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- Eventually `C x plog P x ≤ x²`. -/
theorem eventually_mul_plog_le_sq (C : ℝ) (P : ℕ) :
    ∀ᶠ x in atTop, C * x * plog P x ≤ x ^ 2 := by
  have h := Real.tendsto_log_atTop.eventually (eventually_poly_le_exp C P)
  filter_upwards [h, eventually_gt_atTop 0] with x hx hx0
  simp only [Function.comp_apply, Real.exp_log hx0] at hx
  unfold plog
  nlinarith

/-- Eventually `K (1 + exp^[n] (2f))^K ≤ exp (exp^[n] (f / 2))`. -/
theorem eventually_level_compare (n : ℕ) :
    ∀ K : ℝ, 1 ≤ K → ∀ᶠ f in atTop,
      K * (1 + (Real.exp^[n]) (2 * f)) ^ (⌈K⌉₊) ≤ Real.exp ((Real.exp^[n]) (f / 2)) := by
  induction n with
  | zero =>
    intro K hK
    have h := eventually_poly_le_exp (K * 4 ^ ⌈K⌉₊) ⌈K⌉₊
    have h' := (tendsto_id.atTop_div_const (show (0 : ℝ) < 2 by norm_num)).eventually h
    filter_upwards [h', eventually_ge_atTop 0] with f hf hf0
    simp only [id, Function.iterate_zero] at hf ⊢
    have h1 : 1 + 2 * f ≤ 4 * (1 + f / 2) := by linarith
    have h2 : (1 + 2 * f) ^ ⌈K⌉₊ ≤ (4 * (1 + f / 2)) ^ ⌈K⌉₊ :=
      pow_le_pow_left₀ (by linarith) h1 _
    rw [mul_pow] at h2
    have : K * (1 + 2 * f) ^ ⌈K⌉₊ ≤ K * 4 ^ ⌈K⌉₊ * (1 + f / 2) ^ ⌈K⌉₊ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  | succ n ih =>
    intro K hK
    have hK2 : 1 ≤ 2 * ⌈K⌉₊ := by
      have : 1 ≤ ⌈K⌉₊ := Nat.one_le_iff_ne_zero.2 (by positivity)
      omega
    have hih := ih (2 * ⌈K⌉₊) (by exact_mod_cast hK2)
    have hlarge : ∀ᶠ f in atTop,
        2 * (Real.log K + ⌈K⌉₊ * Real.log 2) ≤ Real.exp ((Real.exp^[n]) (f / 2)) := by
      have h1 : Tendsto (fun f : ℝ => (Real.exp^[n]) (f / 2)) atTop atTop := by
        refine tendsto_atTop_mono (fun f => exp_iter_ge (f / 2) n) ?_
        exact tendsto_id.atTop_div_const (by norm_num)
      exact (Real.tendsto_exp_atTop.comp h1).eventually (eventually_ge_atTop _)
    filter_upwards [hih, hlarge, eventually_ge_atTop 0] with f hf hl hf0
    simp only [Function.iterate_succ_apply']
    set L := (Real.exp^[n]) (2 * f)
    set L' := (Real.exp^[n]) (f / 2)
    have hL0 : 0 ≤ L := le_trans (by linarith) (exp_iter_ge (2 * f) n)
    set k₀ := ⌈K⌉₊
    have hk0 : (k₀ : ℝ) ≤ 2 * k₀ := by have : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _; linarith
    -- `2 k₀ L ≤ e^{L'}`
    have hcast : ⌈(2 : ℝ) * k₀⌉₊ = 2 * k₀ := by
      rw [show (2 : ℝ) * k₀ = ((2 * k₀ : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
    rw [hcast] at hf
    have hLpow : L ≤ (1 + L) ^ (2 * k₀) := by
      have : 1 ≤ 1 + L := by linarith
      calc L ≤ 1 + L := by linarith
        _ = (1 + L) ^ 1 := (pow_one _).symm
        _ ≤ (1 + L) ^ (2 * k₀) := pow_le_pow_right₀ this (by omega)
    have hKL : (2 * k₀ : ℝ) * L ≤ Real.exp L' := by
      have : ((2 * k₀ : ℕ) : ℝ) * L ≤ ((2 * k₀ : ℕ) : ℝ) * (1 + L) ^ (2 * k₀) :=
        mul_le_mul_of_nonneg_left hLpow (by positivity)
      push_cast at this hf ⊢
      linarith
    -- the target inequality via logarithms
    have hlhs : K * (1 + Real.exp L) ^ k₀ ≤ Real.exp (Real.log K + k₀ * Real.log 2 + k₀ * L) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]
      have h1 : 1 + Real.exp L ≤ 2 * Real.exp L := by
        have := Real.one_le_exp hL0; linarith
      have h2 : (1 + Real.exp L) ^ k₀ ≤ (2 * Real.exp L) ^ k₀ :=
        pow_le_pow_left₀ (by positivity) h1 _
      rw [mul_pow] at h2
      have e1 : Real.exp (k₀ * Real.log 2) = 2 ^ k₀ := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
      have e2 : Real.exp (k₀ * L) = Real.exp L ^ k₀ := by
        rw [← Real.exp_nat_mul]
      rw [e1, e2]
      have : K * (1 + Real.exp L) ^ k₀ ≤ K * (2 ^ k₀ * Real.exp L ^ k₀) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      linarith
    refine hlhs.trans (Real.exp_le_exp.2 ?_)
    have : (k₀ : ℝ) * L ≤ Real.exp L' / 2 := by nlinarith
    have : Real.log K + k₀ * Real.log 2 ≤ Real.exp L' / 2 := by linarith
    linarith

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
