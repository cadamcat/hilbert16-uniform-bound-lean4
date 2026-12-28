import Hilbert16.Blueprint.Systems
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalFullComposition
/-! # Triangular regularity of logarithmic action equations -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

def actionLogJacobian (q γ u v : ℝ) : Space 3 →L[ℝ] Space 3 :=
  ContinuousLinearMap.pi ![
    q • (ContinuousLinearMap.proj 0 : Space 3 →L[ℝ] ℝ),
    u • (ContinuousLinearMap.proj 1 : Space 3 →L[ℝ] ℝ) - γ • ContinuousLinearMap.proj 0,
    v • (ContinuousLinearMap.proj 2 : Space 3 →L[ℝ] ℝ) - γ • ContinuousLinearMap.proj 0]

theorem actionLogJacobian_apply (q γ u v : ℝ) (h : Space 3) :
    actionLogJacobian q γ u v h = ![q * h 0, u * h 1 - γ * h 0, v * h 2 - γ * h 0] := by
  ext j
  fin_cases j <;> simp [actionLogJacobian]

theorem actionLogJacobian_bijective (q γ u v : ℝ) (hq : q ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    Function.Bijective (actionLogJacobian q γ u v) := by
  constructor
  · intro x y h
    rw [actionLogJacobian_apply, actionLogJacobian_apply] at h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    have h₂ := congrFun h 2
    change q * x 0 = q * y 0 at h₀
    change u * x 1 - γ * x 0 = u * y 1 - γ * y 0 at h₁
    change v * x 2 - γ * x 0 = v * y 2 - γ * y 0 at h₂
    have he₀ : x 0 = y 0 := mul_left_cancel₀ hq h₀
    have he₁ : x 1 = y 1 := mul_left_cancel₀ hu (by rw [he₀] at h₁; linarith only [h₁])
    have he₂ : x 2 = y 2 := mul_left_cancel₀ hv (by rw [he₀] at h₂; linarith only [h₂])
    ext j
    fin_cases j <;> assumption
  · intro z
    refine ⟨![z 0 / q, (z 1 + γ * (z 0 / q)) / u, (z 2 + γ * (z 0 / q)) / v], ?_⟩
    rw [actionLogJacobian_apply]
    ext j
    fin_cases j <;> simp [hq, hu, hv, mul_div_cancel₀]

def actionLogEquation (q γ Q R : ℝ) (y : Space 3) : Space 3 :=
  ![Real.exp (y 0) - q,
    Real.exp (y 1) + γ * (y 1 - y 0) - Q,
    Real.exp (y 2) + γ * (y 2 - y 0) - R]

/-- The logarithmic action equations have a triangular Jacobian. Their
diagonal consists of the positive scale and the two nonzero action slopes.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem actionLogEquation_hasFDerivAt (q γ Q R : ℝ) (y : Space 3) :
    HasFDerivAt (actionLogEquation q γ Q R)
      (actionLogJacobian (Real.exp (y 0)) γ (Real.exp (y 1) + γ) (Real.exp (y 2) + γ)) y := by
  apply hasFDerivAt_pi.mpr
  intro j
  have h₀ := (ContinuousLinearMap.proj 0 : Space 3 →L[ℝ] ℝ).hasFDerivAt (x := y)
  have h₁ := (ContinuousLinearMap.proj 1 : Space 3 →L[ℝ] ℝ).hasFDerivAt (x := y)
  have h₂ := (ContinuousLinearMap.proj 2 : Space 3 →L[ℝ] ℝ).hasFDerivAt (x := y)
  fin_cases j
  · simpa [actionLogEquation, actionLogJacobian] using h₀.exp.sub_const q
  · convert (h₁.exp.add ((h₁.sub h₀).const_mul γ)).sub_const Q using 1 <;>
      simp [actionLogEquation, actionLogJacobian, add_smul, smul_sub, add_sub_assoc]
  · convert (h₂.exp.add ((h₂.sub h₀).const_mul γ)).sub_const R using 1 <;>
      simp [actionLogEquation, actionLogJacobian, add_smul, smul_sub, add_sub_assoc]

end Hilbert16.RawPackets
