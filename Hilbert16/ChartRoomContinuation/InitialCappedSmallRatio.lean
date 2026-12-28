import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
/-! # Second-derivative control when the cap input is small -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.FlagPaths

private theorem initialCap_coefficient_bounds {r : ℝ} (nonnegative : 0 ≤ r) :
    0 ≤ 1 - (1 + r) * Real.exp (-r) ∧ 1 - (1 + r) * Real.exp (-r) ≤ r ^ 2 / 2 := by
  have multiplied := mul_le_mul_of_nonneg_right
    (show 1 + r ≤ Real.exp r by linarith only [Real.add_one_le_exp r]) (Real.exp_pos (-r)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at multiplied
  refine ⟨by linarith only [multiplied], ?_⟩
  let G (t : ℝ) := (1 + t) * Real.exp (-t) + t ^ 2 / 2 - 1
  have derivative (t : ℝ) : HasDerivAt G (t * (1 - Real.exp (-t))) t := by
    have e : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [Pi.neg_apply, id_eq, mul_neg, mul_one] using ((hasDerivAt_id t).neg.exp)
    have h : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have square : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have squared : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert squared.div_const 2 using 1
      ring
    convert ((h.mul e).add square).sub_const 1 using 1
    ring
  have increasing : MonotoneOn G (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (derivative t).continuousAt).continuousOn
    · exact fun t _ => (derivative t).differentiableAt.differentiableWithinAt
    · intro t inside
      rw [interior_Ici, Set.mem_Ioi] at inside
      rw [(derivative t).deriv]
      exact mul_nonneg inside.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr inside.le)))
  have compare := increasing (Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)) (Set.mem_Ici.mpr nonnegative) nonnegative
  dsimp only [G] at compare
  norm_num at compare
  linarith only [compare]

/-- Differentiate the real cap twice using the positive input and cap
scale. Source: `02-flags.tex:305–322,426–447`. -/
theorem initialCap_second_derivative {x₀ a τ : ℝ} {f : ℝ → ℝ}
    (inputPositive : 0 < x₀) (tuningPositive : 0 < τ) (smooth : Smooth f) (u : ℝ) :
    let y := τ * Real.exp (f u)
    let r := expGap x₀ a u / y
    let s := deriv f u
    deriv (deriv (capFun x₀ a τ f)) u =
      capFun x₀ a τ f u + y * (1 - (1 + r) * Real.exp (-r)) * (s ^ 2 - 1 + deriv (deriv f) u) -
        y * Real.exp (-r) * r ^ 2 * (s - 1) ^ 2 := by
  let X := expGap x₀ a
  let Y (v : ℝ) := τ * Real.exp (f v)
  let R (v : ℝ) := X v / Y v
  let G := capFun x₀ a τ f
  let E (v : ℝ) := Real.exp (-R v)
  let Φ (v : ℝ) := 1 - (1 + R v) * E v
  let s := deriv f u
  have yPositive : 0 < Y u := capValue_pos tuningPositive u
  have fHas : HasDerivAt f s u := ((smooth 1).differentiable (by norm_num) u).hasDerivAt
  have yHas : HasDerivAt Y (Y u * s) u := by
    convert fHas.exp.const_mul τ using 1
    dsimp [Y]
    ring
  have xHas : HasDerivAt X (X u) u := by
    have h := (((expGap_smooth x₀ a) 1).differentiable (by norm_num) u).hasDerivAt
    rwa [deriv_expGap] at h
  have rHas : HasDerivAt R (R u * (1 - s)) u := by
    convert xHas.div yHas yPositive.ne' using 1
    dsimp only [R]
    field_simp [yPositive.ne']
  have eHas : HasDerivAt E (E u * (R u * (s - 1))) u := by
    convert rHas.neg.exp using 1
    simp only [E, Pi.neg_apply]
    ring
  have phiHas : HasDerivAt Φ (E u * (R u) ^ 2 * (1 - s)) u := by
    convert (((rHas.const_add 1).mul eHas).const_sub 1) using 1
    ring
  have sHas : HasDerivAt (fun v => deriv f v - 1) (deriv (deriv f) u) u := by
    have dif : Differentiable ℝ (deriv f) :=
      ContDiff.differentiable_deriv_two (smooth 2)
    exact (dif u).hasDerivAt.sub_const 1
  have first (v : ℝ) : deriv G v = G v + Y v * (deriv f v - 1) * Φ v := by
    have formula := deriv_capFun (a := a) inputPositive tuningPositive smooth v
    change deriv G v = deriv f v * G v + Y v * E v * R v * (1 - deriv f v) at formula
    have value : G v = Y v * (1 - E v) := rfl
    dsimp only [Φ]
    linarith only [formula, congrArg (fun z => (deriv f v - 1) * z) value]
  have gHas : HasDerivAt G (G u + Y u * (s - 1) * Φ u) u := by
    have derivative : HasDerivAt G (deriv G u) u :=
      (((capFun_smooth (a := a) inputPositive tuningPositive smooth) 1).differentiable (by norm_num) u).hasDerivAt
    rwa [first u] at derivative
  rw [show deriv (capFun x₀ a τ f) = fun v => G v + Y v * (deriv f v - 1) * Φ v from funext first]
  have second := (gHas.add ((yHas.mul sHas).mul phiHas)).deriv
  change deriv (fun v => G v + Y v * (deriv f v - 1) * Φ v) u = _ at second
  rw [second]
  change G u + Y u * (s - 1) * Φ u +
    ((Y u * s * (s - 1) + Y u * deriv (deriv f) u) * Φ u +
      Y u * (s - 1) * (E u * (R u) ^ 2 * (1 - s))) =
    G u + Y u * Φ u * (s ^ 2 - 1 + deriv (deriv f) u) -
      Y u * E u * (R u) ^ 2 * (s - 1) ^ 2
  ring

/-- In the small-input regime, an upper bound on the magnitude of the real
second gap jet controls the product of the cap ratio with the square of the
child's real rate. Source: `02-flags.tex:305–322,426–447`. -/
theorem initialCap_ratio_rate_square_of_second_jet {x₀ a τ : ℝ} {f : ℝ → ℝ}
    (inputPositive : 0 < x₀) (tuningPositive : 0 < τ) (smooth : Smooth f) (u : ℝ)
    {C : ℝ} {p : ℕ} (fast : 32 ≤ deriv f u)
    (slow : |deriv (deriv f) u| ≤ (deriv f u) ^ 2 / 16)
    (small : expGap x₀ a u / (τ * Real.exp (f u)) ≤ 1 / 4)
    (gapJet : |deriv (deriv (capFun x₀ a τ f)) u| ≤ C * capFun x₀ a τ f u * plog p (capFun x₀ a τ f u)) :
    (expGap x₀ a u / (τ * Real.exp (f u))) * (deriv f u) ^ 2 ≤
      8 * (1 + C * plog p (capFun x₀ a τ f u)) := by
  let y := τ * Real.exp (f u)
  let r := expGap x₀ a u / y
  let s := deriv f u
  let g := capFun x₀ a τ f u
  let φ := 1 - (1 + r) * Real.exp (-r)
  have yPositive : 0 < y := capValue_pos tuningPositive u
  have rPositive : 0 < r := div_pos (expGap_pos inputPositive a u) yPositive
  have gPositive : 0 < g := capFun_pos inputPositive tuningPositive u
  have smallR : r ≤ 1 / 4 := small
  have fastS : 32 ≤ s := fast
  have slowS : deriv (deriv f) u ≤ s ^ 2 / 16 := (le_abs_self _).trans slow
  obtain ⟨φNonnegative, φCap⟩ := initialCap_coefficient_bounds rPositive.le
  have eLower : 3 / 4 ≤ Real.exp (-r) := by
    have h := Real.add_one_le_exp (-r)
    linarith only [h, smallR]
  have speedSq : 15 / 16 * s ^ 2 ≤ (s - 1) ^ 2 := by
    have h := mul_nonneg (show 0 ≤ s - 32 by linarith only [fastS]) (show 0 ≤ s by linarith only [fastS])
    nlinarith only [h]
  have upper : φ * (s ^ 2 - 1 + deriv (deriv f) u) ≤ 17 / 32 * r ^ 2 * s ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (show s ^ 2 - 1 + deriv (deriv f) u ≤ 17 / 16 * s ^ 2 by
      linarith only [slowS]) φNonnegative
    have e := mul_le_mul_of_nonneg_right φCap (show 0 ≤ 17 / 16 * s ^ 2 by positivity)
    linarith only [h, e]
  have lower : 45 / 64 * r ^ 2 * s ^ 2 ≤ Real.exp (-r) * r ^ 2 * (s - 1) ^ 2 := by
    have h := mul_le_mul eLower speedSq (by positivity : 0 ≤ (15 / 16 : ℝ) * s ^ 2) (Real.exp_pos _).le
    have e := mul_le_mul_of_nonneg_right h (sq_nonneg r)
    linarith only [e]
  have identity : deriv (deriv (capFun x₀ a τ f)) u =
      g + y * φ * (s ^ 2 - 1 + deriv (deriv f) u) - y * Real.exp (-r) * r ^ 2 * (s - 1) ^ 2 :=
    initialCap_second_derivative inputPositive tuningPositive smooth u
  have capBelow : g ≤ y * r := by
    have h := capFun_le_left (a := a) (f := f) inputPositive tuningPositive u
    have eq : y * r = expGap x₀ a u := by dsimp only [r]; field_simp [yPositive.ne']
    rwa [eq]
  have bound : g * (r * s ^ 2) ≤ g * (8 * (1 + C * plog p g)) := by
    have h₁ := mul_le_mul_of_nonneg_left upper yPositive.le
    have h₂ := mul_le_mul_of_nonneg_left lower yPositive.le
    have h₃ := mul_le_mul_of_nonneg_right capBelow (mul_nonneg rPositive.le (sq_nonneg s))
    have h₄ : -(deriv (deriv (capFun x₀ a τ f)) u) ≤ C * g * plog p g := (neg_le_abs _).trans gapJet
    have h₅ : 0 ≤ y * r ^ 2 * s ^ 2 := by positivity
    linarith only [h₁, h₂, h₃, h₄, h₅, identity]
  exact le_of_mul_le_mul_left bound gPositive

#print axioms initialCap_second_derivative
#print axioms initialCap_ratio_rate_square_of_second_jet

end Hilbert16.FramePolynomial.ChartRoomAssembly
