import Hilbert16.Blueprint.Controls
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearizer.Defs
/-!
# The remainder field: definitions

In the inverse coordinates `X = Ξ(ω, Y)` of the profile change and
`z = Z(ω, X, v)` of the linearizer, the remainder is `g̃(ω, Y, v) = (b̄/b) D_r ψ`
at the point `(ω, X, z)`. Source: 10-terminal.tex:220–245.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric

variable {k r : ℕ}

/-- The point `(ω, Ξ(ω, Y), v)` before the state inversion. -/
def remBase (Ξ : ComplexSpace (k + r + 1) → ComplexSpace r) (y : ComplexSpace (k + r + 1)) :
    ComplexSpace (k + r + 1) :=
  mkArgC (argOrdC y) (Ξ y) (y (Fin.last _))

/-- The point `(ω, Ξ(ω, Y), Z(ω, Ξ, v))`. -/
def remPoint (Ξ : ComplexSpace (k + r + 1) → ComplexSpace r) (Z : ComplexSpace (k + r + 1) → ℂ)
    (y : ComplexSpace (k + r + 1)) : ComplexSpace (k + r + 1) :=
  setStateC (remBase Ξ y) (Z (remBase Ξ y))

/-- The remainder value `(b̄/b) D_r ψ` at `remPoint`. -/
def remValue (rt : Fin r → ℚ) (b bbar lin : ComplexSpace (k + r + 1) → ℂ)
    (Ξ : ComplexSpace (k + r + 1) → ComplexSpace r) (Z : ComplexSpace (k + r + 1) → ℂ)
    (y : ComplexSpace (k + r + 1)) : ℂ :=
  bbar (remPoint Ξ Z y) / b (remPoint Ξ Z y) * rateEuler rt lin (remPoint Ξ Z y)

/-- The room of the remainder. -/
def remDomain (ω₀ : ComplexSpace k) (ρ₁ ρr : ℝ) : Set (ComplexSpace (k + r + 1)) :=
  {y | ‖argOrdC y - ω₀‖ < ρ₁ ∧ ‖argProfC y‖ < ρr ∧ ‖y (Fin.last _)‖ < ρr}

theorem ordC_mkArgC (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) :
    argOrdC (mkArgC ω X z) = ω := by
  funext i; simp [argOrdC, mkArgC]

theorem profC_mkArgC (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) :
    argProfC (mkArgC ω X z) = X := by
  funext i; simp [argProfC, mkArgC]

theorem lastC_mkArgC (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) :
    mkArgC ω X z (Fin.last _) = z := by
  simp [mkArgC, Fin.append_right_eq_snoc]

/-- Reassembling the blocks of `w` with a new state is setting the state. -/
theorem mkArgC_blocks (w : ComplexSpace (k + r + 1)) (z : ℂ) :
    mkArgC (argOrdC w) (argProfC w) z = setStateC w z := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [lastC_mkArgC, setStateC_last]
  · rw [show setStateC w z (Fin.castSucc j) = w (Fin.castSucc j) from
      Function.update_of_ne (Fin.castSucc_lt_last j).ne _ _]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · show Fin.append (Fin.append (argOrdC w) (argProfC w)) (fun _ : Fin 1 => z)
          (Fin.castAdd 1 (Fin.castAdd r a)) = w (Fin.castAdd 1 (Fin.castAdd r a))
      rw [Fin.append_left, Fin.append_left]; rfl
    · show Fin.append (Fin.append (argOrdC w) (argProfC w)) (fun _ : Fin 1 => z)
          (Fin.castAdd 1 (Fin.natAdd k a)) = w (Fin.castAdd 1 (Fin.natAdd k a))
      rw [Fin.append_left, Fin.append_right]; rfl

theorem remDomain_isOpen (ω₀ : ComplexSpace k) (ρ₁ ρr : ℝ) :
    IsOpen (remDomain (r := r) ω₀ ρ₁ ρr) := by
  have h1 : Continuous (argOrdC : ComplexSpace (k + r + 1) → ComplexSpace k) :=
    continuous_pi fun i => continuous_apply _
  have h2 : Continuous (argProfC : ComplexSpace (k + r + 1) → ComplexSpace r) :=
    continuous_pi fun j => continuous_apply _
  exact (isOpen_lt (continuous_norm.comp (h1.sub continuous_const)) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp h2) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_apply _)) continuous_const))

end Hilbert16.BoxKernels
