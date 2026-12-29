import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
/-!
Explicit real gap paths and logarithmic absorption in capped paths.
The formulas are those of §2, lines 300–322 and 426–447. The cap's
first derivative is obtained from its actual exponential inputs.
-/

open Set Filter
open scoped Topology

namespace Hilbert16.Separation

/-- The uncapped gap through its specified real anchor. -/
noncomputable def exponentialGap (x₀ u₀ u : ℝ) : ℝ := x₀ * Real.exp (u - u₀)

theorem exponentialGap_pos {x₀ : ℝ} (hx₀ : 0 < x₀) (u₀ u : ℝ) :
    0 < exponentialGap x₀ u₀ u := mul_pos hx₀ (Real.exp_pos _)

/-- The exponential gap has derivative equal to itself. -/
theorem hasDerivAt_exponentialGap (x₀ u₀ u : ℝ) :
    HasDerivAt (exponentialGap x₀ u₀) (exponentialGap x₀ u₀ u) u := by
  change HasDerivAt (fun t => x₀ * Real.exp (t - u₀)) (x₀ * Real.exp (u - u₀)) u
  simpa only [id_eq, mul_one] using
    (((hasDerivAt_id u).sub_const u₀).exp.const_mul x₀)

/-- Differentiating the actual cap value multiplies it by f'. -/
theorem hasDerivAt_capValue {f : ℝ → ℝ} {u L η : ℝ} (hf : HasDerivAt f L u) :
    HasDerivAt (fun t => η * Real.exp (f t)) (L * (η * Real.exp (f u))) u := by
  convert hf.exp.const_mul η using 1
  ring

/-- Exponential attenuation absorbs fixed powers of the logarithm of the
larger input. The constant is explicit and depends only on the fixed order. -/
theorem logarithmic_absorption (N : ℕ) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (x / y) * (1 + Real.log y) ^ N ≤
      (Real.exp 1 * (N.factorial : ℝ)) * (1 + Real.log x) ^ N := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hypos : 0 < y := hxpos.trans_le hxy
  have hxlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogxy : Real.log x ≤ Real.log y := Real.log_le_log hxpos hxy
  let a : ℝ := Real.log y - Real.log x
  have ha : 0 ≤ a := sub_nonneg.mpr hlogxy
  have hpoly : (1 + Real.log y) ^ N ≤ (1 + Real.log x) ^ N * (1 + a) ^ N := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by linarith) _ N
    dsimp only [a]
    nlinarith
  have hseries : (1 + a) ^ N ≤ Real.exp (1 + a) * (N.factorial : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))).mp
      (Real.pow_div_factorial_le_exp (1 + a) (by positivity) N)
  have hexpa : Real.exp a = y / x := by
    dsimp only [a]
    rw [Real.exp_sub, Real.exp_log hypos, Real.exp_log hxpos]
  have hcancel : (x / y) * Real.exp (1 + a) = Real.exp 1 := by
    rw [Real.exp_add, hexpa]
    field_simp
  calc
    _ ≤ (x / y) * ((1 + Real.log x) ^ N * (1 + a) ^ N) :=
      mul_le_mul_of_nonneg_left hpoly (div_nonneg hxpos.le hypos.le)
    _ ≤ (x / y) * ((1 + Real.log x) ^ N *
        (Real.exp (1 + a) * (N.factorial : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hseries (pow_nonneg (by linarith) _))
        (div_nonneg hxpos.le hypos.le)
    _ = ((x / y) * Real.exp (1 + a)) * (N.factorial : ℝ) *
        (1 + Real.log x) ^ N := by ring
    _ = _ := by rw [hcancel]

end Hilbert16.Separation
