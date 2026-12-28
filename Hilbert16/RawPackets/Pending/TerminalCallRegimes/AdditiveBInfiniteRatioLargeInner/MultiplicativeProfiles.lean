import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SlowScale
/-! # Exact signed profiles at fixed multiplicative clock cuts

The identities hold for independent positive clock arguments. They precede
the physical graph ties and may therefore be differentiated on that domain.
Source: 06-additive.tex:129–168; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint

/-- Multiplying the inner physical clock retains the same logarithmic
coefficient and changes the action by a constant.
Source: 06-additive.tex:146–168; 11-counting.tex:734–778. -/
theorem multiplicative_action_reanchor (q δ c w : ℝ)
    (hq : 0 < q) (hc : 0 < c) (hw : 0 < w) :
    action (c * q) (δ / c) w = action q δ w - δ * q * Real.log c := by
  unfold action
  rw [Real.log_div hw.ne' (mul_pos hc hq).ne', Real.log_mul hc.ne' hq.ne',
    Real.log_div hw.ne' hq.ne']
  field_simp
  <;> ring

/-- The damped signed amplitudes reproduce every original slow profile
exactly at the new independent clocks c*q and Q/c.
Source: 06-additive.tex:129–168; 11-counting.tex:734–778. -/
theorem multiplicative_slow_reanchor (P : SlowProfileList) (q Q c w : ℝ)
    (χ : Space P.count) (hq : 0 < q) (hQ : 0 < Q) (hc : 0 < c) (hw : 0 < w) :
    slowProfiles P (c * q) (Q / c) w (multiplicativeSlow P c χ) =
      slowProfiles P q Q w χ := by
  funext i
  simp only [slowProfiles, multiplicativeSlow, Real.rpow_eq_pow]
  by_cases hi : P.exponent i < 0
  · simp only [if_pos hi]
    rw [mul_assoc, ← Real.mul_rpow hc.le (div_pos hw (mul_pos hc hq)).le]
    have heq : c * (w / (c * q)) = w / q := by field_simp
    rw [heq]
  · simp only [if_neg hi]
    rw [Real.rpow_neg_eq_inv_rpow, mul_assoc,
      ← Real.mul_rpow (inv_pos.mpr hc).le (div_pos hw (div_pos hQ hc)).le]
    have heq : c⁻¹ * (w / (Q / c)) = w / Q := by field_simp
    rw [heq]

/-- Left fast amplitudes for the inner physical clock c*q. -/
def multiplicativeLeft (E : ChargeList) (β : Fin E.count → ℚ)
    (q δ c : ℝ) (e : Space E.count) : Space E.count :=
  fun i => e i * c ^ (β i : ℝ) *
    Real.exp (-(E.weight i : ℝ) * (c * q - q + δ * q * Real.log c))

/-- Right fast amplitudes for the outer action clock Q/c. -/
def multiplicativeRight (H : ChargeList) (ν : Fin H.count → ℚ)
    (q Q δ c : ℝ) (d : Space H.count) : Space H.count :=
  fun i => d i * c ^ (-(ν i : ℝ)) *
    Real.exp (-(H.weight i : ℝ) * (Q - Q / c - δ * q * Real.log c))

/-- The left multiplicative amplitude reproduces the full original signed
fast profile throughout the independent positive domain.
Source: 06-additive.tex:146–168; 10-terminal.tex:540–555,925–945. -/
theorem multiplicative_left_reanchor (E : ChargeList) (β : Fin E.count → ℚ)
    (q δ c w : ℝ) (e : Space E.count) (hq : 0 < q) (hc : 0 < c) (hw : 0 < w) :
    additiveLeftProfiles E β (c * q) (δ / c) w (multiplicativeLeft E β q δ c e) =
      additiveLeftProfiles E β q δ w e := by
  funext i
  simp only [additiveLeftProfiles, multiplicativeLeft, Real.rpow_eq_pow]
  rw [multiplicative_action_reanchor q δ c w hq hc hw]
  have hp : c ^ (β i : ℝ) * (w / (c * q)) ^ (β i : ℝ) = (w / q) ^ (β i : ℝ) := by
    rw [← Real.mul_rpow hc.le (div_pos hw (mul_pos hc hq)).le]
    congr 1
    field_simp
  have he : Real.exp (-(E.weight i : ℝ) * (c * q - q + δ * q * Real.log c)) *
      Real.exp (-(E.weight i : ℝ) * (action q δ w - δ * q * Real.log c - c * q)) =
      Real.exp (-(E.weight i : ℝ) * (action q δ w - q)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = e i * (c ^ (β i : ℝ) * (w / (c * q)) ^ (β i : ℝ)) *
        (Real.exp (-(E.weight i : ℝ) * (c * q - q + δ * q * Real.log c)) *
          Real.exp (-(E.weight i : ℝ) * (action q δ w - δ * q * Real.log c - c * q))) := by ring
    _ = _ := by rw [hp, he]

/-- The right multiplicative amplitude reproduces the full original signed
fast profile throughout the independent positive domain.
Source: 06-additive.tex:146–168; 10-terminal.tex:540–555,925–945. -/
theorem multiplicative_right_reanchor (H : ChargeList) (ν : Fin H.count → ℚ)
    (q Q δ c w : ℝ) (d : Space H.count)
    (hq : 0 < q) (hQ : 0 < Q) (hc : 0 < c) (hw : 0 < w) :
    additiveRightProfiles H ν (c * q) (Q / c) (δ / c) w
        (multiplicativeRight H ν q Q δ c d) =
      additiveRightProfiles H ν q Q δ w d := by
  funext i
  simp only [additiveRightProfiles, multiplicativeRight, Real.rpow_eq_pow]
  rw [multiplicative_action_reanchor q δ c w hq hc hw]
  have hp : c ^ (-(ν i : ℝ)) * (w / (Q / c)) ^ (ν i : ℝ) = (w / Q) ^ (ν i : ℝ) := by
    rw [Real.rpow_neg_eq_inv_rpow,
      ← Real.mul_rpow (inv_pos.mpr hc).le (div_pos hw (div_pos hQ hc)).le]
    congr 1
    field_simp
  have he : Real.exp (-(H.weight i : ℝ) * (Q - Q / c - δ * q * Real.log c)) *
      Real.exp (-(H.weight i : ℝ) * (Q / c - (action q δ w - δ * q * Real.log c))) =
      Real.exp (-(H.weight i : ℝ) * (Q - action q δ w)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = d i * (c ^ (-(ν i : ℝ)) * (w / (Q / c)) ^ (ν i : ℝ)) *
        (Real.exp (-(H.weight i : ℝ) * (Q - Q / c - δ * q * Real.log c)) *
          Real.exp (-(H.weight i : ℝ) * (Q / c - (action q δ w - δ * q * Real.log c)))) := by ring
    _ = _ := by rw [hp, he]

end Hilbert16.RawPackets.AdditiveBActionNormalization
