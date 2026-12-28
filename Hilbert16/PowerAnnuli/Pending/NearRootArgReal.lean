import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.PowerAnnuli.NearRootBase
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# The near-root factor argument of a real point is real

At a real argument with positive state the powers `z^β` are real, so the
annulus factor argument is the complexification of a real point.
Source: 10-terminal.tex:404-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC)
open Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

private theorem congrArg₂' {α β γ : Sort _} (f : α → β → γ) {x x' : α} {y y' : β}
    (hx : x = x') (hy : y = y') : f x y = f x' y' :=
  hx ▸ hy ▸ rfl

private lemma complexify_append {m n : ℕ} (u : Space m) (v : Space n) :
    complexify (Fin.append u v) = Fin.append (complexify u) (complexify v) := by
  ext idx
  refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
  · simp [complexify, Fin.append_left]
  · simp [complexify, Fin.append_right]

/- Proof sketch. Take `y` the real formula: ordinary block `s₀⁻¹ * x i'`,
profile block `(x i₁ + x i₂) * Real.rpow (x last) β_j`, state `0`. Prove
equality coordinatewise with `Fin.addCases`, `complexify`, `Complex.ofReal_mul`,
`Complex.ofReal_add`, `Complex.ofReal_inv` and `Complex.ofReal_cpow`
(`0 ≤ x last`) for `((x last : ℂ) ^ ((β : ℝ) : ℂ)) = ((x last ^ β : ℝ) : ℂ)`.
`argOrdC`, `argProfC` of `complexify x` unfold to coordinates. -/
theorem nearRootArg_real (N : AnnulusData P ε) (s₀ : ℝ)
    (x : Space (nrOrdCount N + N.profiles.count + 1)) (hx : 0 < x (Fin.last _)) :
    ∃ y : Space (N.factor.ordinaryCount + N.profiles.count + 1),
      nearRootArg N s₀ (complexify x) = complexify y := by
  let y₁ : Space N.factor.ordinaryCount :=
    fun i => s₀⁻¹ * x (Fin.castAdd 1 (Fin.castAdd N.profiles.count (Fin.castAdd N.profiles.count i)))
  let y₂ : Space N.profiles.count :=
    fun j =>
      (x (Fin.castAdd 1 (Fin.natAdd (nrOrdCount N) j)) +
       x (Fin.castAdd 1 (Fin.castAdd N.profiles.count (Fin.natAdd N.factor.ordinaryCount j)))) *
      x (Fin.last _) ^ (N.profiles.statePower j : ℝ)
  let y₃ : Space 1 := fun _ => 0
  refine ⟨Fin.append (Fin.append y₁ y₂) y₃, ?_⟩
  rw [complexify_append, complexify_append]
  unfold nearRootArg
  apply congrArg₂' Fin.append
  · apply congrArg₂' Fin.append
    · ext i
      simp only [y₁, complexify, Pi.smul_apply, smul_eq_mul, argOrdC, Complex.ofReal_mul,
        Complex.ofReal_inv]
    · ext j
      simp only [y₂, complexify, argProfC, argOrdC]
      rw [Complex.ofReal_mul, Complex.ofReal_add]
      have h_pow := Complex.ofReal_cpow (le_of_lt hx) (N.profiles.statePower j : ℝ)
      rw [← h_pow]
  · ext i
    simp [y₃, complexify]

end Hilbert16.PowerAnnuli
