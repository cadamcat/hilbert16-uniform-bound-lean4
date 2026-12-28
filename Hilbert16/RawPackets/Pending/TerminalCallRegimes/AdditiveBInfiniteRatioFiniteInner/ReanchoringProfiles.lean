import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CenterSource
/-! # Exact residual additive profiles after changing the initial clock

The new outer clock is an action clock. Both signs of each rational power
are retained, including the action-clock factor in the right amplitude.
Source: 06-additive.tex:62–86; 10-terminal.tex:530–555,890–945;
11-counting.tex:734–767.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Hilbert16.Blueprint

/-- Changing the initial physical clock subtracts a constant from the
same action function. Its derivative and logarithmic coefficient agree. -/
theorem reanchored_action (q δ v w : ℝ) (hq : 0 < q) (hv : 0 < v) (hw : 0 < w) :
    action v (δ * q / v) w = action q δ w - action q δ v + v := by
  unfold action
  rw [div_mul_cancel₀ _ hv.ne', Real.log_div hw.ne' hv.ne',
    Real.log_div hw.ne' hq.ne', Real.log_div hv.ne' hq.ne']
  ring

private theorem ratio_power_chain (q v w r : ℝ) (hq : 0 < q) (hv : 0 < v) (hw : 0 < w) :
    Real.rpow (v / q) r * Real.rpow (w / v) r = Real.rpow (w / q) r := by
  simp only [Real.rpow_eq_pow]
  rw [← Real.mul_rpow (div_pos hv hq).le (div_pos hw hv).le]
  congr 1
  field_simp

/-- Slow powers retain their original denominator after the exact
amplitude change at the new initial and outer action clocks. -/
def reanchoredSlow (A : SlowProfileList) (q Q v R : ℝ) (χ : Space A.count) : Space A.count :=
  fun i => χ i * Real.rpow (if A.exponent i < 0 then v / q else R / Q) (A.exponent i : ℝ)

theorem slowProfiles_reanchored (A : SlowProfileList) (q Q v R w : ℝ)
    (χ : Space A.count) (hq : 0 < q) (hQ : 0 < Q) (hv : 0 < v)
    (hR : 0 < R) (hw : 0 < w) :
    slowProfiles A v R w (reanchoredSlow A q Q v R χ) = slowProfiles A q Q w χ := by
  ext i
  simp only [slowProfiles, reanchoredSlow]
  by_cases hi : A.exponent i < 0
  · simp only [if_pos hi]
    rw [mul_assoc, ratio_power_chain q v w _ hq hv hw]
  · simp only [if_neg hi]
    rw [mul_assoc, ratio_power_chain Q R w _ hQ hR hw]

/-- The new right amplitude includes the ratio of the new action endpoint
to the original action endpoint, as well as the omitted action tail. -/
def reanchoredRight (A : ChargeList) (ν : Fin A.count → ℚ) (q Q δ v R : ℝ)
    (d : Space A.count) : Space A.count :=
  fun i => d i * Real.rpow (R / Q) (ν i : ℝ) *
    Real.exp (-(A.weight i : ℝ) * (Q - action q δ v - (R - v)))

/-- Evaluating the old full left profile at the new initial point gives
exactly the new independent left amplitude. -/
theorem additiveLeftProfiles_reanchored (A : ChargeList) (β : Fin A.count → ℚ)
    (q δ v w : ℝ) (e : Space A.count) (hq : 0 < q) (hv : 0 < v) (hw : 0 < w) :
    additiveLeftProfiles A β v (δ * q / v) w (additiveLeftProfiles A β q δ v e) =
      additiveLeftProfiles A β q δ w e := by
  ext i
  simp only [additiveLeftProfiles]
  rw [reanchored_action q δ v w hq hv hw]
  have hp := ratio_power_chain q v w (β i : ℝ) hq hv hw
  have he : Real.exp (-(A.weight i : ℝ) * (action q δ v - q)) *
      Real.exp (-(A.weight i : ℝ) * (action q δ w - action q δ v + v - v)) =
        Real.exp (-(A.weight i : ℝ) * (action q δ w - q)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = e i * (Real.rpow (v / q) (β i : ℝ) * Real.rpow (w / v) (β i : ℝ)) *
        (Real.exp (-(A.weight i : ℝ) * (action q δ v - q)) *
          Real.exp (-(A.weight i : ℝ) * (action q δ w - action q δ v + v - v))) := by ring
    _ = _ := by rw [hp, he]

/-- The right profile is unchanged throughout the physical interval;
the new endpoint in its denominator is the new action endpoint. -/
theorem additiveRightProfiles_reanchored (A : ChargeList) (ν : Fin A.count → ℚ)
    (q Q δ v R w : ℝ) (d : Space A.count) (hq : 0 < q) (hQ : 0 < Q)
    (hv : 0 < v) (hR : 0 < R) (hw : 0 < w) :
    additiveRightProfiles A ν v R (δ * q / v) w (reanchoredRight A ν q Q δ v R d) =
      additiveRightProfiles A ν q Q δ w d := by
  ext i
  simp only [additiveRightProfiles, reanchoredRight]
  rw [reanchored_action q δ v w hq hv hw]
  have hp := ratio_power_chain Q R w (ν i : ℝ) hQ hR hw
  have he : Real.exp (-(A.weight i : ℝ) * (Q - action q δ v - (R - v))) *
      Real.exp (-(A.weight i : ℝ) * (R - (action q δ w - action q δ v + v))) =
        Real.exp (-(A.weight i : ℝ) * (Q - action q δ w)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = d i * (Real.rpow (R / Q) (ν i : ℝ) * Real.rpow (w / R) (ν i : ℝ)) *
        (Real.exp (-(A.weight i : ℝ) * (Q - action q δ v - (R - v))) *
          Real.exp (-(A.weight i : ℝ) * (R - (action q δ w - action q δ v + v)))) := by ring
    _ = _ := by rw [hp, he]

end Hilbert16.RawPackets.AdditiveBActionNormalization
