import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ClockAnalytic
/-! # Triangular derivatives of the full logarithmic cut equations

The original scale, original action endpoint, four physical cuts and
the reanchored action endpoint remain independent ambient coordinates.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Hilbert16.Blueprint

def cutLogEquation (q Q γ : ℝ) (u : Space 4) (h : ℝ) (y : Space 7) : Space 7 :=
  ![Real.exp (y 0) - q, Real.exp (y 1) - Q,
    Real.exp (y 2) + γ * (y 2 - y 0) - (q + u 0),
    Real.exp (y 3) + γ * (y 3 - y 0) - (q + u 1),
    Real.exp (y 4) + γ * (y 4 - y 0) - (q + u 2),
    Real.exp (y 5) + γ * (y 5 - y 0) - (q + u 3),
    Real.exp (y 6) - Real.exp (y 2) - h]

def cutLogJacobian (e : Space 7) (γ : ℝ) : Space 7 →L[ℝ] Space 7 :=
  ContinuousLinearMap.pi ![
    e 0 • ContinuousLinearMap.proj 0, e 1 • ContinuousLinearMap.proj 1,
    (e 2 + γ) • ContinuousLinearMap.proj 2 - γ • ContinuousLinearMap.proj 0,
    (e 3 + γ) • ContinuousLinearMap.proj 3 - γ • ContinuousLinearMap.proj 0,
    (e 4 + γ) • ContinuousLinearMap.proj 4 - γ • ContinuousLinearMap.proj 0,
    (e 5 + γ) • ContinuousLinearMap.proj 5 - γ • ContinuousLinearMap.proj 0,
    e 6 • ContinuousLinearMap.proj 6 - e 2 • ContinuousLinearMap.proj 2]

theorem cutLogJacobian_apply (e : Space 7) (γ : ℝ) (v : Space 7) :
    cutLogJacobian e γ v = ![e 0 * v 0, e 1 * v 1,
      (e 2 + γ) * v 2 - γ * v 0, (e 3 + γ) * v 3 - γ * v 0,
      (e 4 + γ) * v 4 - γ * v 0, (e 5 + γ) * v 5 - γ * v 0,
      e 6 * v 6 - e 2 * v 2] := by
  ext j
  fin_cases j <;> simp [cutLogJacobian]

theorem cutLogJacobian_bijective (e : Space 7) (γ : ℝ)
    (h₀ : e 0 ≠ 0) (h₁ : e 1 ≠ 0) (h₂ : e 2 + γ ≠ 0)
    (h₃ : e 3 + γ ≠ 0) (h₄ : e 4 + γ ≠ 0) (h₅ : e 5 + γ ≠ 0)
    (h₆ : e 6 ≠ 0) : Function.Bijective (cutLogJacobian e γ) := by
  constructor
  · intro x y h
    have hcoord (j : Fin 7) := congrFun h j
    rw [cutLogJacobian_apply, cutLogJacobian_apply] at hcoord
    have he₀ : x 0 = y 0 := mul_left_cancel₀ h₀ (hcoord 0)
    have he₁ : x 1 = y 1 := mul_left_cancel₀ h₁ (hcoord 1)
    have he₂ : x 2 = y 2 := mul_left_cancel₀ h₂ (by
      have hh := hcoord 2; change (e 2 + γ) * x 2 - γ * x 0 = (e 2 + γ) * y 2 - γ * y 0 at hh
      rw [he₀] at hh; linarith only [hh])
    have he₃ : x 3 = y 3 := mul_left_cancel₀ h₃ (by
      have hh := hcoord 3; change (e 3 + γ) * x 3 - γ * x 0 = (e 3 + γ) * y 3 - γ * y 0 at hh
      rw [he₀] at hh; linarith only [hh])
    have he₄ : x 4 = y 4 := mul_left_cancel₀ h₄ (by
      have hh := hcoord 4; change (e 4 + γ) * x 4 - γ * x 0 = (e 4 + γ) * y 4 - γ * y 0 at hh
      rw [he₀] at hh; linarith only [hh])
    have he₅ : x 5 = y 5 := mul_left_cancel₀ h₅ (by
      have hh := hcoord 5; change (e 5 + γ) * x 5 - γ * x 0 = (e 5 + γ) * y 5 - γ * y 0 at hh
      rw [he₀] at hh; linarith only [hh])
    have he₆ : x 6 = y 6 := mul_left_cancel₀ h₆ (by
      have hh := hcoord 6; change e 6 * x 6 - e 2 * x 2 = e 6 * y 6 - e 2 * y 2 at hh
      rw [he₂] at hh; linarith only [hh])
    ext j
    fin_cases j <;> assumption
  · intro z
    let v₀ := z 0 / e 0
    let v₂ := (z 2 + γ * v₀) / (e 2 + γ)
    refine ⟨![v₀, z 1 / e 1, v₂, (z 3 + γ * v₀) / (e 3 + γ),
      (z 4 + γ * v₀) / (e 4 + γ), (z 5 + γ * v₀) / (e 5 + γ),
      (z 6 + e 2 * v₂) / e 6], ?_⟩
    rw [cutLogJacobian_apply]
    ext j
    fin_cases j <;> simp [v₀, v₂, h₀, h₁, h₂, h₃, h₄, h₅, h₆, mul_div_cancel₀]

/-- Every action diagonal keeps its signed logarithmic correction.
Only its nonvanishing is required, with no uniform inverse bound. -/
theorem cutLogEquation_hasFDerivAt (q Q γ : ℝ) (u : Space 4) (h : ℝ) (y : Space 7) :
    HasFDerivAt (cutLogEquation q Q γ u h)
      (cutLogJacobian (fun j => Real.exp (y j)) γ) y := by
  apply hasFDerivAt_pi.mpr
  intro j
  have hd (i : Fin 7) := (ContinuousLinearMap.proj i : Space 7 →L[ℝ] ℝ).hasFDerivAt (x := y)
  fin_cases j
  · simpa [cutLogEquation, cutLogJacobian] using (hd 0).exp.sub_const q
  · simpa [cutLogEquation, cutLogJacobian] using (hd 1).exp.sub_const Q
  · convert ((hd 2).exp.add (((hd 2).sub (hd 0)).const_mul γ)).sub_const (q + u 0) using 1 <;>
      simp [cutLogEquation, cutLogJacobian, add_smul, smul_sub, add_sub_assoc]
  · convert ((hd 3).exp.add (((hd 3).sub (hd 0)).const_mul γ)).sub_const (q + u 1) using 1 <;>
      simp [cutLogEquation, cutLogJacobian, add_smul, smul_sub, add_sub_assoc]
  · convert ((hd 4).exp.add (((hd 4).sub (hd 0)).const_mul γ)).sub_const (q + u 2) using 1 <;>
      simp [cutLogEquation, cutLogJacobian, add_smul, smul_sub, add_sub_assoc]
  · convert ((hd 5).exp.add (((hd 5).sub (hd 0)).const_mul γ)).sub_const (q + u 3) using 1 <;>
      simp [cutLogEquation, cutLogJacobian, add_smul, smul_sub, add_sub_assoc]
  · simpa [cutLogEquation, cutLogJacobian] using ((hd 6).exp.sub (hd 2).exp).sub_const h

end Hilbert16.RawPackets.AdditiveBActionNormalization
