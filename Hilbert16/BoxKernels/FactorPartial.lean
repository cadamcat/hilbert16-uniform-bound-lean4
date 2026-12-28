import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Hilbert16.Blueprint.Systems
/-!
# Partial value of an analytic level factor

On the zero set of an analytic scalar, a differentiable factorization
`f = g * u` evaluates `u` as the ratio of the partial derivatives. A
nonzero partial of `f` therefore forces the factor itself to be nonzero.
Source: 10-terminal.tex:764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Filter
open scoped Topology

/-- At a zero of `g`, the partial derivative of `g * u` is `u` times the
partial derivative of `g`. -/
theorem level_factor_partial {n : ℕ} (f g u : Space n → ℝ) (c : Space n) (j : Fin n)
    (hf : DifferentiableAt ℝ f c) (hg : DifferentiableAt ℝ g c)
    (hu : DifferentiableAt ℝ u c) (hgc : g c = 0)
    (heq : ∀ᶠ x in 𝓝 c, f x = g x * u x) :
    fderiv ℝ f c (Pi.single j 1) =
      fderiv ℝ g c (Pi.single j 1) * u c := by
  have hprod : HasFDerivAt (g * u) (g c • fderiv ℝ u c + u c • fderiv ℝ g c) c :=
    hg.hasFDerivAt.mul hu.hasFDerivAt
  have heq' : f =ᶠ[𝓝 c] g * u := by
    filter_upwards [heq] with x hx
    simpa [Pi.mul_apply] using hx
  rw [heq'.fderiv_eq, hprod.fderiv, hgc]
  simp [Pi.smul_apply, smul_apply, zero_smul, zero_add, mul_comm]

/-- A factorization whose numerator has nonzero partial derivative is itself
nonzero at the level point. -/
theorem level_factor_ne_zero {n : ℕ} (f g u : Space n → ℝ) (c : Space n) (j : Fin n)
    (hf : DifferentiableAt ℝ f c) (hg : DifferentiableAt ℝ g c)
    (hu : DifferentiableAt ℝ u c) (hgc : g c = 0)
    (heq : ∀ᶠ x in 𝓝 c, f x = g x * u x)
    (hpartial : fderiv ℝ f c (Pi.single j 1) ≠ 0) :
    u c ≠ 0 := by
  intro hzero
  have hvalue := level_factor_partial f g u c j hf hg hu hgc heq
  rw [hzero, mul_zero] at hvalue
  exact hpartial hvalue

#print axioms level_factor_partial
#print axioms level_factor_ne_zero

end Hilbert16.BoxKernels
