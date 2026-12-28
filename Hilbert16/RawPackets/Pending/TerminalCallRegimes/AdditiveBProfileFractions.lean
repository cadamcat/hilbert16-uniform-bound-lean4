import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Exact reanchoring of signed additive profiles

The internal amplitudes are values of the original full weighted profiles.
Every real power keeps its sign; the left profile is anchored at the start
and the right profile at the end of the local interval.
Source: 10-terminal.tex:530–555; 11-counting.tex:734–750.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

/-- Multiplicative powers factor at a positive intermediate endpoint,
including negative powers. Source: 10-terminal.tex:540–555. -/
private theorem additive_profile_power_reanchor (q w₀ w p : ℝ)
    (hq : 0 < q) (hw₀ : 0 < w₀) (hw : 0 < w) :
    Real.rpow (w / q) p = Real.rpow (w₀ / q) p * Real.rpow (w / w₀) p := by
  simp only [Real.rpow_eq_pow]
  rw [← Real.mul_rpow (div_nonneg hw₀.le hq.le) (div_nonneg hw.le hw₀.le)]
  congr 1
  field_simp

/-- The exact left internal amplitude retains the original signed power
and the original weighted exponential. Source: 10-terminal.tex:540–555. -/
theorem additiveB_left_profile_reanchor (E : ChargeList) (β : Fin E.count → ℚ)
    (q δ w₀ w : ℝ) (e : Space E.count)
    (hq : 0 < q) (hw₀ : 0 < w₀) (hw : 0 < w) :
    additiveLeftProfiles E β q δ w e = fun i =>
      additiveLeftProfiles E β q δ w₀ e i * Real.rpow (w / w₀) (β i : ℝ) *
        Real.exp (-(E.weight i : ℝ) * (action q δ w - action q δ w₀)) := by
  funext i
  simp only [additiveLeftProfiles]
  rw [additive_profile_power_reanchor q w₀ w (β i) hq hw₀ hw]
  have hexp : Real.exp (-(E.weight i : ℝ) * (action q δ w - q)) =
      Real.exp (-(E.weight i : ℝ) * (action q δ w₀ - q)) *
        Real.exp (-(E.weight i : ℝ) * (action q δ w - action q δ w₀)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- The exact right internal amplitude is anchored at the local final
endpoint, with the reversed action difference and its original signed power.
Source: 10-terminal.tex:540–555. -/
theorem additiveB_right_profile_reanchor (H : ChargeList) (ν : Fin H.count → ℚ)
    (q Q δ w₁ w : ℝ) (d : Space H.count)
    (hQ : 0 < Q) (hw₁ : 0 < w₁) (hw : 0 < w) :
    additiveRightProfiles H ν q Q δ w d = fun i =>
      additiveRightProfiles H ν q Q δ w₁ d i * Real.rpow (w / w₁) (ν i : ℝ) *
        Real.exp (-(H.weight i : ℝ) * (action q δ w₁ - action q δ w)) := by
  funext i
  simp only [additiveRightProfiles]
  rw [additive_profile_power_reanchor Q w₁ w (ν i) hQ hw₁ hw]
  have hexp : Real.exp (-(H.weight i : ℝ) * (Q - action q δ w)) =
      Real.exp (-(H.weight i : ℝ) * (Q - action q δ w₁)) *
        Real.exp (-(H.weight i : ℝ) * (action q δ w₁ - action q δ w)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- Negative slow powers keep the initial endpoint and nonnegative slow
powers keep the final endpoint when a local interval is introduced.
Source: 10-terminal.tex:540–555. -/
theorem additiveB_slow_profile_reanchor (S : SlowProfileList)
    (q Q w₀ w₁ w : ℝ) (χ : Space S.count)
    (hq : 0 < q) (hQ : 0 < Q) (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw : 0 < w) :
    slowProfiles S q Q w χ =
      slowProfiles S w₀ w₁ w (fun i =>
        if S.exponent i < 0 then slowProfiles S q Q w₀ χ i
        else slowProfiles S q Q w₁ χ i) := by
  funext i
  simp only [slowProfiles]
  split
  · rw [additive_profile_power_reanchor q w₀ w (S.exponent i) hq hw₀ hw]
    ring
  · rw [additive_profile_power_reanchor Q w₁ w (S.exponent i) hQ hw₁ hw]
    ring

end Hilbert16.RawPackets
