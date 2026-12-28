import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.TerminalRecipe
/-!
# Ambient derivatives of mixed terminal recipes

An ambient derivative of a mixed passage acts on the two clocks and on the
bounded arguments. On a recipe term it differentiates the analytic coefficient
(in the bounded arguments and in the ordinary parts of the clocks, which move
with the clocks at fixed flag scales) and each factor of the formal monomial:
the affine exponentials, the clock powers and their inverses, and the powers of
the detuning `H = W - c L` and of its inverse. The derivative of a recipe is
again a recipe, with eleven terms per term.

Source: `08-mixed.tex:65–95,1366–1408`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint

variable {a : ℕ}

/-- The numerical factor of the `k`-th monomial piece of the derivative of a mixed
monomial in the clock direction `(vL, vW)`: pieces `1–5` differentiate in `L`
(exponential, clock power, inverse power, detuning power, inverse detuning
power), pieces `6–10` in `W`. -/
def mixedMonomialFactor (μ : MixedMonomial) (vL vW : ℝ) (k : ℕ) : ℂ :=
  match k with
  | 1 => -(μ.rate 0 : ℂ) * vL
  | 2 => (μ.clockPower 0 : ℂ) * vL
  | 3 => -(μ.inversePower 0 : ℂ) * vL
  | 4 => -(μ.slope : ℂ) * (μ.detuningPower : ℂ) * vL
  | 5 => (μ.slope : ℂ) * (μ.inverseDetuningPower : ℂ) * vL
  | 6 => -(μ.rate 1 : ℂ) * vW
  | 7 => (μ.clockPower 1 : ℂ) * vW
  | 8 => -(μ.inversePower 1 : ℂ) * vW
  | 9 => (μ.detuningPower : ℂ) * vW
  | 10 => -(μ.inverseDetuningPower : ℂ) * vW
  | _ => 0

/-- The monomial of the `k`-th piece of the derivative of a mixed monomial. -/
def mixedMonomialShift (μ : MixedMonomial) (k : ℕ) : MixedMonomial :=
  match k with
  | 2 => { μ with clockPower := Function.update μ.clockPower 0 (μ.clockPower 0 - 1) }
  | 3 => { μ with inversePower := Function.update μ.inversePower 0 (μ.inversePower 0 + 1) }
  | 4 => { μ with detuningPower := μ.detuningPower - 1 }
  | 5 => { μ with inverseDetuningPower := μ.inverseDetuningPower + 1 }
  | 7 => { μ with clockPower := Function.update μ.clockPower 1 (μ.clockPower 1 - 1) }
  | 8 => { μ with inversePower := Function.update μ.inversePower 1 (μ.inversePower 1 + 1) }
  | 9 => { μ with detuningPower := μ.detuningPower - 1 }
  | 10 => { μ with inverseDetuningPower := μ.inverseDetuningPower + 1 }
  | _ => μ

/-- The derivative of a recipe in an ambient direction with bounded part `vb` and
clock components `(vL, vW)`: term `11 p` differentiates the coefficient of term
`p`, terms `11 p + k` (`1 ≤ k ≤ 10`) the factors of its monomial. -/
def mixedRecipeDerivative (vb : Space a) (vL vW : ℝ) (R : MixedTerminalRecipe a) :
    MixedTerminalRecipe a where
  coefficient sign p := fun xb oL oW =>
    if p % 11 = 0 then
      fderiv ℝ (fun y => R.coefficient sign (p / 11) y oL oW) xb vb +
        (vL : ℂ) * deriv (fun s => R.coefficient sign (p / 11) xb s oW) oL +
        (vW : ℂ) * deriv (fun s => R.coefficient sign (p / 11) xb oL s) oW
    else mixedMonomialFactor (R.monomial sign (p / 11)) vL vW (p % 11) *
      R.coefficient sign (p / 11) xb oL oW
  monomial sign p := mixedMonomialShift (R.monomial sign (p / 11)) (p % 11)

variable {e h q : ℕ}

/-- The recipe of an ambient derivative word: the outermost letter last applied,
each letter the unit direction of a kernel coordinate read through the layout. -/
def mixedRecipeJet (layout : Space a ≃L[ℝ] MixedArguments e h q) :
    List (Fin a) → MixedTerminalRecipe a → MixedTerminalRecipe a
  | [], R => R
  | j :: rest, R =>
      let v := layout (Pi.single j 1)
      mixedRecipeDerivative (layout.symm (0, 0, v.2.2)) v.1 v.2.1 (mixedRecipeJet layout rest R)

end Hilbert16.MixedLayers
