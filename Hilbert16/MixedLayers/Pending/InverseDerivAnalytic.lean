import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
/-!
# Derivatives of the reciprocal along a nonvanishing analytic function
-/

noncomputable section

namespace Hilbert16.MixedLayers

open scoped Topology

private theorem deriv_inv_comp_at {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x)
    (hx : f x ≠ 0) :
    deriv (fun y => (f y)⁻¹) x = -deriv f x / (f x) ^ 2 := by
  have hi : AnalyticAt ℂ (fun y => (f y)⁻¹) x := hf.inv hx
  have hEq : (fun y => f y * (f y)⁻¹) =ᶠ[nhds x] (fun _ => (1 : ℂ)) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds
      (compl_singleton_mem_nhds_iff.mpr hx)] with y hy
    exact mul_inv_cancel₀ hy
  have hdEq := hEq.deriv_eq
  rw [deriv_fun_mul hf.differentiableAt hi.differentiableAt, deriv_const] at hdEq
  have hrel : deriv f x / (f x) ^ 2 + deriv (fun y => (f y)⁻¹) x = 0 := by
    calc
      _ = (deriv f x * (f x)⁻¹ + f x * deriv (fun y => (f y)⁻¹) x) * (f x)⁻¹ := by
        field_simp [hx]
      _ = 0 := by rw [hdEq]; simp
  linear_combination hrel

private theorem deriv_pow_succ (n : ℕ) (x : ℂ) :
    deriv (fun z : ℂ => z ^ (n + 1)) x = (n + 1 : ℂ) * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : DifferentiableAt ℂ (fun z : ℂ => z ^ (n + 1)) x :=
      (analyticAt_id.pow (n + 1)).differentiableAt
    have hpow : x ^ Nat.succ n = x ^ n * x := by
      simpa [Nat.succ_eq_add_one] using (pow_succ x n)
    calc
      deriv (fun z : ℂ => z ^ (Nat.succ n + 1)) x =
          deriv (fun z : ℂ => z ^ (n + 1) * z) x := by congr 1
      _ = (↑n + 1) * x ^ n * x + x ^ (n + 1) := by
          rw [deriv_fun_mul hp differentiableAt_fun_id, ih, deriv_id'']
          simp
      _ = ((↑n + 1) + 1) * (x ^ n * x) := by
          rw [pow_succ]
          simpa [mul_assoc] using (add_mul ((n : ℂ) + 1) 1 (x ^ n * x)).symm
      _ = ((Nat.succ n : ℂ) + 1) * x ^ Nat.succ n := by
          simp [Nat.cast_succ, hpow]

private theorem deriv_inv_pow_succ (n : ℕ) {x : ℂ} (hx : x ≠ 0) :
    deriv (fun z : ℂ => (z ^ (n + 1))⁻¹) x =
      -((n + 1 : ℂ) * (x ^ (n + 2))⁻¹) := by
  have hpow : AnalyticAt ℂ (fun z : ℂ => z ^ (n + 1)) x := analyticAt_id.pow (n + 1)
  rw [deriv_inv_comp_at (f := fun z : ℂ => z ^ (n + 1)) hpow (pow_ne_zero _ hx),
    deriv_pow_succ]
  field_simp [hx]
  rw [pow_succ, pow_succ]
  ring

private theorem iteratedDeriv_inv_formula (j : ℕ) {x : ℂ} (hx : x ≠ 0) :
    iteratedDeriv j (fun z : ℂ => z⁻¹) x =
      (-1 : ℂ) ^ j * (j.factorial : ℂ) * (x ^ (j + 1))⁻¹ := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have hEq : (iteratedDeriv j (fun z : ℂ => z⁻¹)) =ᶠ[𝓝 x]
        (fun y => (-1 : ℂ) ^ j * (j.factorial : ℂ) * (y ^ (j + 1))⁻¹) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact ih hy
    rw [hEq.deriv_eq, deriv_const_mul_field, deriv_inv_pow_succ j hx]
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    ring

/- Proof sketch. On `{z | z ≠ 0}`, `iteratedDeriv j (fun z => z⁻¹) z = (-1) ^ j * j ! * (z ^ (j + 1))⁻¹`
(induction on `j`: `iteratedDeriv_succ`, the derivative of `z ↦ (z ^ (j+1))⁻¹` on the open
set `{z ≠ 0}`, using `Filter.EventuallyEq.deriv_eq`; or Mathlib's `iteratedDeriv_inv`
/`iter_deriv_zpow` if available). Then the composite is
`(-1) ^ j * j ! * ((g x) ^ (j + 1))⁻¹`, analytic on `U` by `AnalyticOnNhd.pow`,
`AnalyticOnNhd.inv` (with `hg0`) and constant multiplication. -/
/-- The derivatives of `z ↦ z⁻¹` at a nonvanishing analytic function are analytic. -/
theorem analyticOnNhd_iteratedDeriv_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {g : E → ℂ} (hg : AnalyticOnNhd ℂ g U) (hg0 : ∀ x ∈ U, g x ≠ 0) (j : ℕ) :
    AnalyticOnNhd ℂ (fun x => iteratedDeriv j (fun z : ℂ => z⁻¹) (g x)) U := by
  let c : ℂ := (-1 : ℂ) ^ j * (j.factorial : ℂ)
  intro x hx
  have hright : AnalyticAt ℂ (fun y => c • (g y ^ (j + 1))⁻¹) x := by
    have hpow : AnalyticAt ℂ (fun y => (g y ^ (j + 1))⁻¹) x :=
      ((hg x hx).pow (j + 1)).inv (pow_ne_zero _ (hg0 x hx))
    exact hpow.const_smul (c := c)
  have hEq :
      (fun y => iteratedDeriv j (fun z : ℂ => z⁻¹) (g y)) =ᶠ[𝓝 x]
        (fun y => c • (g y ^ (j + 1))⁻¹) := by
    filter_upwards [((hg x hx).continuousAt).preimage_mem_nhds
        (compl_singleton_mem_nhds_iff.mpr (hg0 x hx))] with y hy
    simpa [c, mul_assoc] using iteratedDeriv_inv_formula j hy
  exact hright.congr hEq.symm

end Hilbert16.MixedLayers
