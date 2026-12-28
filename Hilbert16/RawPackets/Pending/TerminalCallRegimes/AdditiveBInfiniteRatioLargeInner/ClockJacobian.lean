import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionArguments
/-! # Scalar equations for multiplicative action cuts

The two cut times precede the original scale logs and four physical-point
logs. Their independent equations have a triangular scalar Jacobian.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Hilbert16.Blueprint

def largeInnerClockEquation (q Q γ T : ℝ) (u : Space 2) (y : Space 8) : Space 8 :=
  ![y 0 - u 0, y 1 - u 1, Real.exp (y 2) - q, Real.exp (y 3) - Q,
    Real.exp (y 4) + γ * (y 4 - y 2) - (q + T),
    Real.exp (y 5) + γ * (y 5 - y 2) - (q + y 1),
    Real.exp (y 6) + γ * (y 6 - y 2) - (Q - T),
    Real.exp (y 7) + γ * (y 7 - y 2) - Q]

def largeInnerClockJacobian (e : Space 8) (γ : ℝ) : Space 8 →L[ℝ] Space 8 :=
  ContinuousLinearMap.pi ![
    ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1,
    e 2 • ContinuousLinearMap.proj 2, e 3 • ContinuousLinearMap.proj 3,
    (e 4 + γ) • ContinuousLinearMap.proj 4 - γ • ContinuousLinearMap.proj 2,
    (e 5 + γ) • ContinuousLinearMap.proj 5 - γ • ContinuousLinearMap.proj 2 -
      ContinuousLinearMap.proj 1,
    (e 6 + γ) • ContinuousLinearMap.proj 6 - γ • ContinuousLinearMap.proj 2,
    (e 7 + γ) • ContinuousLinearMap.proj 7 - γ • ContinuousLinearMap.proj 2]

theorem largeInnerClockJacobian_apply (e : Space 8) (γ : ℝ) (v : Space 8) :
    largeInnerClockJacobian e γ v = ![v 0, v 1, e 2 * v 2, e 3 * v 3,
      (e 4 + γ) * v 4 - γ * v 2,
      (e 5 + γ) * v 5 - γ * v 2 - v 1,
      (e 6 + γ) * v 6 - γ * v 2,
      (e 7 + γ) * v 7 - γ * v 2] := by
  ext j
  fin_cases j <;> simp [largeInnerClockJacobian]

theorem largeInnerClockJacobian_bijective (e : Space 8) (γ : ℝ)
    (h₂ : e 2 ≠ 0) (h₃ : e 3 ≠ 0) (h₄ : e 4 + γ ≠ 0)
    (h₅ : e 5 + γ ≠ 0) (h₆ : e 6 + γ ≠ 0) (h₇ : e 7 + γ ≠ 0) :
    Function.Bijective (largeInnerClockJacobian e γ) := by
  constructor
  · intro x y h
    have hc (j : Fin 8) := congrFun h j
    rw [largeInnerClockJacobian_apply, largeInnerClockJacobian_apply] at hc
    have he₀ : x 0 = y 0 := hc 0
    have he₁ : x 1 = y 1 := hc 1
    have he₂ : x 2 = y 2 := mul_left_cancel₀ h₂ (hc 2)
    have he₃ : x 3 = y 3 := mul_left_cancel₀ h₃ (hc 3)
    have he₄ : x 4 = y 4 := mul_left_cancel₀ h₄ (by
      have hh := hc 4
      change (e 4 + γ) * x 4 - γ * x 2 = (e 4 + γ) * y 4 - γ * y 2 at hh
      rw [he₂] at hh
      linarith only [hh])
    have he₅ : x 5 = y 5 := mul_left_cancel₀ h₅ (by
      have hh := hc 5
      change (e 5 + γ) * x 5 - γ * x 2 - x 1 = (e 5 + γ) * y 5 - γ * y 2 - y 1 at hh
      rw [he₂, he₁] at hh
      linarith only [hh])
    have he₆ : x 6 = y 6 := mul_left_cancel₀ h₆ (by
      have hh := hc 6
      change (e 6 + γ) * x 6 - γ * x 2 = (e 6 + γ) * y 6 - γ * y 2 at hh
      rw [he₂] at hh
      linarith only [hh])
    have he₇ : x 7 = y 7 := mul_left_cancel₀ h₇ (by
      have hh := hc 7
      change (e 7 + γ) * x 7 - γ * x 2 = (e 7 + γ) * y 7 - γ * y 2 at hh
      rw [he₂] at hh
      linarith only [hh])
    ext j
    fin_cases j <;> assumption
  · intro z
    let v₂ := z 2 / e 2
    refine ⟨![z 0, z 1, v₂, z 3 / e 3, (z 4 + γ * v₂) / (e 4 + γ),
      (z 5 + γ * v₂ + z 1) / (e 5 + γ),
      (z 6 + γ * v₂) / (e 6 + γ), (z 7 + γ * v₂) / (e 7 + γ)], ?_⟩
    rw [largeInnerClockJacobian_apply]
    ext j
    fin_cases j <;> simp [v₂, h₂, h₃, h₄, h₅, h₆, h₇, mul_div_cancel₀] <;> ring

theorem largeInnerClockEquation_hasFDerivAt (q Q γ T : ℝ) (u : Space 2) (y : Space 8) :
    HasFDerivAt (largeInnerClockEquation q Q γ T u)
      (largeInnerClockJacobian (fun j => Real.exp (y j)) γ) y := by
  apply hasFDerivAt_pi.mpr
  intro j
  have hd (i : Fin 8) := (ContinuousLinearMap.proj i : Space 8 →L[ℝ] ℝ).hasFDerivAt (x := y)
  fin_cases j
  · simpa [largeInnerClockEquation, largeInnerClockJacobian] using (hd 0).sub_const (u 0)
  · simpa [largeInnerClockEquation, largeInnerClockJacobian] using (hd 1).sub_const (u 1)
  · simpa [largeInnerClockEquation, largeInnerClockJacobian] using (hd 2).exp.sub_const q
  · simpa [largeInnerClockEquation, largeInnerClockJacobian] using (hd 3).exp.sub_const Q
  · convert ((hd 4).exp.add (((hd 4).sub (hd 2)).const_mul γ)).sub_const (q + T) using 1 <;>
      simp [largeInnerClockEquation, largeInnerClockJacobian, add_smul, smul_sub, add_sub_assoc, Pi.add_def, Pi.sub_def]
  · convert ((hd 5).exp.add (((hd 5).sub (hd 2)).const_mul γ)).sub
      ((hd 1).const_add q) using 1 <;>
      simp [largeInnerClockEquation, largeInnerClockJacobian, add_smul, smul_sub, add_sub_assoc, Pi.add_def, Pi.sub_def]
  · convert ((hd 6).exp.add (((hd 6).sub (hd 2)).const_mul γ)).sub_const (Q - T) using 1 <;>
      simp [largeInnerClockEquation, largeInnerClockJacobian, add_smul, smul_sub, add_sub_assoc, Pi.add_def, Pi.sub_def]
  · convert ((hd 7).exp.add (((hd 7).sub (hd 2)).const_mul γ)).sub_const Q using 1 <;>
      simp [largeInnerClockEquation, largeInnerClockJacobian, add_smul, smul_sub, add_sub_assoc, Pi.add_def, Pi.sub_def]

end Hilbert16.RawPackets.AdditiveBActionNormalization
