import Hilbert16.Blueprint.Controls
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
/-!
# The linearizer of a moving simple zero: definitions

For `g(ω, X, z)` with a moving simple zero `c(ω, X)`, write `u = z - c`,
`b = ∂_z g(ω, X, c)`, the Taylor quotients
`q₁(u) = ∫₀¹ (1 - t) ∂²_z g(ω, X, c + t u) dt` and `q = b + u q₁` (so that
`g(ω, X, c + u) = u q(u)`), the potential `G(u) = u ∫₀¹ q₁(t u)/q(t u) dt`
(a primitive of `q₁/q`), and the linearizer `ψ = u exp(-G(u))`, which
satisfies `ψ_z g = b ψ`. Source: 10-terminal.tex:207–218.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric

variable {k r : ℕ}

/-- The second Taylor quotient `q₁(w, u) = ∫₀¹ (1 - t) ∂²_z g(ω, X, c + t u) dt`. -/
def taylorQ1 (g c : ComplexSpace (k + r + 1) → ℂ) (w : ComplexSpace (k + r + 1)) (u : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) * stateDeriv (stateDeriv g) (setStateC w (c w + (t : ℂ) * u))

/-- The first Taylor quotient `q(w, u) = b(w) + u q₁(w, u)`. -/
def taylorQ (g c : ComplexSpace (k + r + 1) → ℂ) (w : ComplexSpace (k + r + 1)) (u : ℂ) : ℂ :=
  stateDeriv g (setStateC w (c w)) + u * taylorQ1 g c w u

/-- The quotient `q₁/q`. -/
def taylorRatio (g c : ComplexSpace (k + r + 1) → ℂ) (w : ComplexSpace (k + r + 1)) (u : ℂ) : ℂ :=
  taylorQ1 g c w u / taylorQ g c w u

/-- The potential `G(w, u) = u ∫₀¹ (q₁/q)(w, t u) dt`. -/
def linPotential (g c : ComplexSpace (k + r + 1) → ℂ) (w : ComplexSpace (k + r + 1)) (u : ℂ) : ℂ :=
  u * ∫ t in (0 : ℝ)..1, taylorRatio g c w ((t : ℂ) * u)

/-- The linearizer `ψ(w) = u exp(-G(w, u))`, `u = z - c(w)`. -/
def linearizerOf (g c : ComplexSpace (k + r + 1) → ℂ) (w : ComplexSpace (k + r + 1)) : ℂ :=
  (w (Fin.last _) - c w) * Complex.exp (-linPotential g c w (w (Fin.last _) - c w))

theorem setStateC_setStateC (w : ComplexSpace (k + r + 1)) (ζ ξ : ℂ) :
    setStateC (setStateC w ζ) ξ = setStateC w ξ := by
  unfold setStateC; exact Function.update_idem _ _ _

theorem setStateC_last (w : ComplexSpace (k + r + 1)) (ζ : ℂ) :
    setStateC w ζ (Fin.last _) = ζ := by
  unfold setStateC; exact Function.update_self _ _ _

theorem argOrdC_setStateC (w : ComplexSpace (k + r + 1)) (ζ : ℂ) :
    argOrdC (setStateC w ζ) = argOrdC w := by
  funext i
  simp only [argOrdC, setStateC]
  rw [Function.update_of_ne]
  exact (Fin.castSucc_lt_last _).ne

theorem argProfC_setStateC (w : ComplexSpace (k + r + 1)) (ζ : ℂ) :
    argProfC (setStateC w ζ) = argProfC w := by
  funext i
  simp only [argProfC, setStateC]
  rw [Function.update_of_ne]
  exact (Fin.castSucc_lt_last _).ne

theorem mem_baseBoxC_setStateC {ω₀ : ComplexSpace k} {ρ : ℝ} {w : ComplexSpace (k + r + 1)}
    (ζ : ℂ) (hw : w ∈ baseBoxC ω₀ ρ) : setStateC w ζ ∈ baseBoxC ω₀ ρ := by
  refine ⟨?_, ?_⟩
  · rw [argOrdC_setStateC]; exact hw.1
  · rw [argProfC_setStateC]; exact hw.2

/-- The state derivative at a shifted state is the derivative of the shifted
state line. -/
theorem stateDeriv_setStateC_add (F : ComplexSpace (k + r + 1) → ℂ) (w : ComplexSpace (k + r + 1))
    (a v : ℂ) :
    stateDeriv F (setStateC w (a + v)) = deriv (fun v => F (setStateC w (a + v))) v := by
  unfold stateDeriv
  rw [setStateC_last]
  simp only [setStateC_setStateC]
  exact (deriv_comp_const_add (fun ζ => F (setStateC w ζ)) a v).symm

end Hilbert16.BoxKernels
