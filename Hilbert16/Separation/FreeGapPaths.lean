import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Separation.CappedGap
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

theorem exponentialGap_anchor (x₀ u₀ : ℝ) : exponentialGap x₀ u₀ u₀ = x₀ := by
  simp [exponentialGap]

theorem exponentialGap_pos {x₀ : ℝ} (hx₀ : 0 < x₀) (u₀ u : ℝ) :
    0 < exponentialGap x₀ u₀ u := mul_pos hx₀ (Real.exp_pos _)

/-- The exponential gap has derivative equal to itself. -/
theorem hasDerivAt_exponentialGap (x₀ u₀ u : ℝ) :
    HasDerivAt (exponentialGap x₀ u₀) (exponentialGap x₀ u₀ u) u := by
  change HasDerivAt (fun t => x₀ * Real.exp (t - u₀)) (x₀ * Real.exp (u - u₀)) u
  simpa only [id_eq, mul_one] using
    (((hasDerivAt_id u).sub_const u₀).exp.const_mul x₀)

/-- Every fixed-order derivative of an uncapped gap is the gap itself. -/
theorem iteratedDeriv_exponentialGap (x₀ u₀ : ℝ) (r : ℕ) :
    iteratedDeriv r (exponentialGap x₀ u₀) = exponentialGap x₀ u₀ := by
  have hderiv : deriv (exponentialGap x₀ u₀) = exponentialGap x₀ u₀ :=
    funext fun u => (hasDerivAt_exponentialGap x₀ u₀ u).deriv
  induction r with
  | zero => exact iteratedDeriv_zero
  | succ r ih => rw [iteratedDeriv_succ, ih, hderiv]

theorem tendsto_exponentialGap_atTop {x₀ : ℝ} (hx₀ : 0 < x₀) (u₀ : ℝ) :
    Tendsto (exponentialGap x₀ u₀) atTop atTop := by
  have hshift : Tendsto (fun u : ℝ => u - u₀) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b + u₀)] with u hu
    linarith
  have hexp : Tendsto (fun u : ℝ => Real.exp (u - u₀)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hshift
  exact Tendsto.const_mul_atTop hx₀ hexp

/-- The actual capped gap, with cap value η exp(f). -/
noncomputable def cappedGapPath (x₀ u₀ η : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  cappedGap (exponentialGap x₀ u₀ u) (η * Real.exp (f u))

theorem cappedGapPath_pos {x₀ η : ℝ} (hx₀ : 0 < x₀) (hη : 0 < η)
    (u₀ : ℝ) (f : ℝ → ℝ) (u : ℝ) : 0 < cappedGapPath x₀ u₀ η f u :=
  cappedGap_pos (exponentialGap_pos hx₀ u₀ u) (mul_pos hη (Real.exp_pos _))

/-- The anchor input from the cap formula gives the prescribed gap on the
actual exponential path. -/
theorem cappedGapPath_anchor {g η u₀ : ℝ} {f : ℝ → ℝ}
    (hg : 0 < g) (hgy : g < η * Real.exp (f u₀)) :
    cappedGapPath (cappedGapInput g (η * Real.exp (f u₀))) u₀ η f u₀ = g := by
  simpa only [cappedGapPath, exponentialGap_anchor] using cappedGap_anchor hg hgy

/-- Differentiating the actual cap value multiplies it by f'. -/
theorem hasDerivAt_capValue {f : ℝ → ℝ} {u L η : ℝ} (hf : HasDerivAt f L u) :
    HasDerivAt (fun t => η * Real.exp (f t)) (L * (η * Real.exp (f u))) u := by
  convert hf.exp.const_mul η using 1
  ring

/-- The actual capped path obeys the explicit quotient derivative formula. -/
theorem hasDerivAt_cappedGapPath {f : ℝ → ℝ} {u L x₀ u₀ η : ℝ}
    (hf : HasDerivAt f L u) (hx₀ : 0 < x₀) (hη : 0 < η) :
    HasDerivAt (cappedGapPath x₀ u₀ η f)
      (cappedGapPath x₀ u₀ η f u *
        ((η * Real.exp (f u) + L * exponentialGap x₀ u₀ u) /
          (exponentialGap x₀ u₀ u + η * Real.exp (f u)))) u :=
  hasDerivAt_cappedGap (hasDerivAt_exponentialGap x₀ u₀ u) (hasDerivAt_capValue hf)
    (add_pos (exponentialGap_pos hx₀ u₀ u) (mul_pos hη (Real.exp_pos _))).ne'

/-- For a cap whose controlling logarithm has derivative at least one, the
gap's derivative lies between the gap and that derivative times the gap. -/
theorem cappedGapPath_deriv_bounds {f : ℝ → ℝ} {u L x₀ u₀ η : ℝ}
    (hf : HasDerivAt f L u) (hx₀ : 0 < x₀) (hη : 0 < η) (hL : 1 ≤ L) :
    cappedGapPath x₀ u₀ η f u ≤ deriv (cappedGapPath x₀ u₀ η f) u ∧
      deriv (cappedGapPath x₀ u₀ η f) u ≤ L * cappedGapPath x₀ u₀ η f u := by
  have hbounds := deriv_cappedGap_div_bounds
    (hasDerivAt_exponentialGap x₀ u₀ u) (hasDerivAt_capValue hf)
    (exponentialGap_pos hx₀ u₀ u) (mul_pos hη (Real.exp_pos _)) hL
  change 1 ≤ deriv (cappedGapPath x₀ u₀ η f) u / cappedGapPath x₀ u₀ η f u ∧
    deriv (cappedGapPath x₀ u₀ η f) u / cappedGapPath x₀ u₀ η f u ≤ L at hbounds
  have hpos := cappedGapPath_pos hx₀ hη u₀ f u
  constructor
  · simpa only [one_mul] using (le_div_iff₀ hpos).mp hbounds.1
  · exact (div_le_iff₀ hpos).mp hbounds.2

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

#print axioms Hilbert16.Separation.iteratedDeriv_exponentialGap
#print axioms Hilbert16.Separation.cappedGapPath_anchor
#print axioms Hilbert16.Separation.hasDerivAt_cappedGapPath
#print axioms Hilbert16.Separation.cappedGapPath_deriv_bounds
#print axioms Hilbert16.Separation.logarithmic_absorption
