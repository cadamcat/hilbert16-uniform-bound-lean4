import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Real parts of complex-analytic maps as bounded analytic operations

A complex-analytic scalar map on a ball of complex points, with real center,
restricts to real points; its real part (or imaginary part) is a bounded
analytic operation on the real ball of half the radius.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Metric

/-- The real part of a complex-analytic map, on the real ball of half the
radius of its analyticity ball. -/
def reOp {n : ℕ} (f : ComplexSpace n → ℂ) (c : Space n) (ρ : ℝ) (hρ : 0 < ρ)
    (hf : AnalyticOnNhd ℂ f (ball (complexify c) (2 * ρ))) : BoundedAnalyticOperation n where
  center := c
  radius := ρ
  radius_positive := hρ
  value := fun y => (f (complexify y)).re
  analytic := by
    intro y hy
    have hy' : complexify y ∈ ball (complexify c) (2 * ρ) := by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      have e : complexify y - complexify c = complexify (y - c) := by
        funext i; simp [complexify]
      rw [e, norm_complexify]
      exact hy
    have h1 : AnalyticAt ℝ f (complexify y) := (hf _ hy').restrictScalars
    have h2 : AnalyticAt ℝ (fun y : Space n => complexify y) y := by
      have e : (fun y : Space n => complexify y) = ⇑(complexifyLinear n) := by
        funext y; simp
      rw [e]
      exact (complexifyLinear n).analyticAt y
    exact Complex.reCLM.analyticAt _ |>.comp (h1.comp h2)

theorem reOp_value {n : ℕ} (f : ComplexSpace n → ℂ) (c : Space n) (ρ : ℝ) (hρ : 0 < ρ)
    (hf : AnalyticOnNhd ℂ f (ball (complexify c) (2 * ρ))) (y : Space n) :
    (reOp f c ρ hρ hf).value y = (f (complexify y)).re := rfl

/-- The imaginary part of a complex-analytic map, on the real ball of half the
radius of its analyticity ball. -/
def imOp {n : ℕ} (f : ComplexSpace n → ℂ) (c : Space n) (ρ : ℝ) (hρ : 0 < ρ)
    (hf : AnalyticOnNhd ℂ f (ball (complexify c) (2 * ρ))) : BoundedAnalyticOperation n where
  center := c
  radius := ρ
  radius_positive := hρ
  value := fun y => (f (complexify y)).im
  analytic := by
    intro y hy
    have hy' : complexify y ∈ ball (complexify c) (2 * ρ) := by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      have e : complexify y - complexify c = complexify (y - c) := by
        funext i; simp [complexify]
      rw [e, norm_complexify]
      exact hy
    have h1 : AnalyticAt ℝ f (complexify y) := (hf _ hy').restrictScalars
    have h2 : AnalyticAt ℝ (fun y : Space n => complexify y) y := by
      have e : (fun y : Space n => complexify y) = ⇑(complexifyLinear n) := by
        funext y; simp
      rw [e]
      exact (complexifyLinear n).analyticAt y
    exact Complex.imCLM.analyticAt _ |>.comp (h1.comp h2)

theorem imOp_value {n : ℕ} (f : ComplexSpace n → ℂ) (c : Space n) (ρ : ℝ) (hρ : 0 < ρ)
    (hf : AnalyticOnNhd ℂ f (ball (complexify c) (2 * ρ))) (y : Space n) :
    (imOp f c ρ hρ hf).value y = (f (complexify y)).im := rfl

#print axioms reOp
#print axioms imOp

end Hilbert16.TerminalAnnuli
