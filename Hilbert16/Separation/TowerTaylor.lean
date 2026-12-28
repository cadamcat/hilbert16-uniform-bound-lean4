import Hilbert16.Separation.BlockBoundary
import Hilbert16.Separation.TowerTaylorStep
/-!
Finite exponential towers retain a quadratic Taylor bound with their
actual logarithmic derivative. One smallness condition at the final
level controls every earlier exponential input. The Taylor coefficient
grows linearly with the tower depth.
Source: §2, lines 324–336 and 449–468; §3, lines 959–977.
-/

namespace Hilbert16.Separation

/-- The logarithmic speed of an exponential tower with initial value x
and initial logarithmic speed L. -/
noncomputable def expTowerLogSpeed : ℕ → ℝ → ℝ → ℝ
  | 0, _, L => L
  | depth + 1, x, L => (Real.exp^[depth]) x * expTowerLogSpeed depth x L

/-- The recursive logarithmic speed agrees with the actual finite
exponential derivative multiplier after multiplication by the value. -/
theorem expTowerLogSpeed_mul_value (depth : ℕ) (x L : ℝ) :
    (Real.exp^[depth]) x * expTowerLogSpeed depth x L =
      expIterateMultiplier depth x * (x * L) := by
  induction depth with
  | zero => simp only [Function.iterate_zero, id_eq, expTowerLogSpeed,
      expIterateMultiplier, Finset.range_zero, Finset.prod_empty, one_mul]
  | succ depth ih =>
    rw [expTowerLogSpeed, Function.iterate_succ_apply', expIterateMultiplier,
      Finset.prod_range_succ]
    change Real.exp ((Real.exp^[depth]) x) *
        ((Real.exp^[depth]) x * expTowerLogSpeed depth x L) =
      (expIterateMultiplier depth x * Real.exp ((Real.exp^[depth]) x)) * (x * L)
    rw [ih]
    ring

theorem expTowerLogSpeed_nonneg {x L : ℝ} (hx : 1 ≤ x) (hL : 0 ≤ L)
    (depth : ℕ) : 0 ≤ expTowerLogSpeed depth x L := by
  induction depth with
  | zero => exact hL
  | succ depth ih =>
    exact mul_nonneg (zero_le_one.trans (one_le_exp_iterate hx depth)) ih

/-- Tower logarithmic speeds increase with depth when every real level
is at least one. -/
theorem expTowerLogSpeed_monotone {x L : ℝ} (hx : 1 ≤ x) (hL : 0 ≤ L) :
    Monotone (fun depth => expTowerLogSpeed depth x L) := by
  apply monotone_nat_of_le_succ
  intro depth
  change expTowerLogSpeed depth x L ≤ (Real.exp^[depth]) x * expTowerLogSpeed depth x L
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_exp_iterate hx depth)
    (expTowerLogSpeed_nonneg hx hL depth)

/-- A quadratic model at the initial real value propagates through every
exponential level. All intermediate smallness conditions follow from
the final logarithmic speed and a single depth-dependent coefficient. -/
theorem norm_exp_iterate_linear_remainder_le {w : ℂ} {x L v K : ℝ}
    (hx : 1 ≤ x) (hL : 0 ≤ L) (hK : 0 ≤ K) (depth : ℕ)
    (hsmall : |v| * expTowerLogSpeed depth x L ≤
      1 / (4 * (K + 4 * (depth : ℝ) + 1)))
    (herr : ‖w - (x : ℂ) - Complex.I * (v : ℂ) * ((x * L : ℝ) : ℂ)‖ ≤
      K * v ^ 2 * x * L ^ 2) :
    ‖(Complex.exp^[depth]) w - (((Real.exp^[depth]) x : ℝ) : ℂ) -
      Complex.I * (v : ℂ) *
        ((((Real.exp^[depth]) x * expTowerLogSpeed depth x L : ℝ)) : ℂ)‖ ≤
      (K + 4 * (depth : ℝ)) * v ^ 2 * (Real.exp^[depth]) x *
        expTowerLogSpeed depth x L ^ 2 := by
  revert hsmall
  induction depth with
  | zero =>
    intro _
    simpa only [Function.iterate_zero, id_eq, expTowerLogSpeed,
      Nat.cast_zero, mul_zero, add_zero] using herr
  | succ depth ih =>
    intro hsmall
    let T := (Real.exp^[depth]) x
    let α := expTowerLogSpeed depth x L
    let C := K + 4 * (depth : ℝ)
    have hT : 1 ≤ T := one_le_exp_iterate hx depth
    have hα : 0 ≤ α := expTowerLogSpeed_nonneg hx hL depth
    have hC : 0 ≤ C := by dsimp only [C]; positivity
    have hcut : 1 / (4 * (K + 4 * ((depth + 1 : ℕ) : ℝ) + 1)) ≤
        1 / (4 * (C + 1)) := by
      apply one_div_le_one_div_of_le (by positivity)
      dsimp only [C]
      push_cast
      linarith
    have hinputSmall : |v| * (T * α) ≤ 1 / (4 * (C + 1)) := by
      exact hsmall.trans hcut
    have hpreviousSmall : |v| * expTowerLogSpeed depth x L ≤
        1 / (4 * (K + 4 * (depth : ℝ) + 1)) := by
      have hmono := mul_le_mul_of_nonneg_left
        (expTowerLogSpeed_monotone hx hL (Nat.le_succ depth)) (abs_nonneg v)
      exact hmono.trans (hsmall.trans hcut)
    have hprevious := ih hpreviousSmall
    change ‖(Complex.exp^[depth]) w - (T : ℂ) -
      Complex.I * (v : ℂ) * ((T * α : ℝ) : ℂ)‖ ≤ C * v ^ 2 * T * α ^ 2 at hprevious
    have hT0 : 0 ≤ T := zero_le_one.trans hT
    have hTsq : T ≤ T ^ 2 := by
      nlinarith only [mul_nonneg hT0 (sub_nonneg.mpr hT)]
    have hscale := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hTsq (sq_nonneg α))
      (mul_nonneg hC (sq_nonneg v))
    have hinput : ‖(Complex.exp^[depth]) w - (T : ℂ) -
        Complex.I * (v : ℂ) * ((T * α : ℝ) : ℂ)‖ ≤ C * v ^ 2 * (T * α) ^ 2 := by
      nlinarith only [hprevious, hscale]
    have hstep := norm_exp_linear_remainder_le (mul_nonneg hT0 hα) hC hinputSmall hinput
    convert hstep using 1 <;>
      simp only [Function.iterate_succ_apply', expTowerLogSpeed]
    dsimp only [T, α, C]
    push_cast
    ring

/-- The squared tower has the same single final-speed guard and retains
the square of its real value in the quadratic error. -/
theorem norm_sq_exp_iterate_linear_remainder_le {w : ℂ} {x L v K : ℝ}
    (hx : 1 ≤ x) (hL : 0 ≤ L) (hK : 0 ≤ K) (depth : ℕ)
    (hsmall : |v| * expTowerLogSpeed depth x L ≤
      1 / (4 * (K + 4 * (depth : ℝ) + 1)))
    (herr : ‖w - (x : ℂ) - Complex.I * (v : ℂ) * ((x * L : ℝ) : ℂ)‖ ≤
      K * v ^ 2 * x * L ^ 2) :
    ‖((Complex.exp^[depth]) w) ^ 2 - ((((Real.exp^[depth]) x) ^ 2 : ℝ) : ℂ) -
      Complex.I * (v : ℂ) *
        ((2 * ((Real.exp^[depth]) x) ^ 2 * expTowerLogSpeed depth x L : ℝ) : ℂ)‖ ≤
      (2 * (K + 4 * (depth : ℝ)) + 4) * v ^ 2 * ((Real.exp^[depth]) x) ^ 2 *
        expTowerLogSpeed depth x L ^ 2 := by
  have hTaylor := norm_exp_iterate_linear_remainder_le hx hL hK depth hsmall herr
  exact norm_scaled_sq_linear_remainder_le
    (zero_lt_one.trans_le (one_le_exp_iterate hx depth))
    (expTowerLogSpeed_nonneg hx hL depth) (by positivity) hsmall hTaylor

end Hilbert16.Separation

#print axioms Hilbert16.Separation.expTowerLogSpeed_mul_value
#print axioms Hilbert16.Separation.expTowerLogSpeed_nonneg
#print axioms Hilbert16.Separation.expTowerLogSpeed_monotone
#print axioms Hilbert16.Separation.norm_exp_iterate_linear_remainder_le
#print axioms Hilbert16.Separation.norm_sq_exp_iterate_linear_remainder_le
