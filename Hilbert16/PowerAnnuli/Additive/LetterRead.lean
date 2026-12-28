import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.AnnularDiagonal
/-!
# Real readings of residual data on a ball of ordinary blocks and profiles

For residual data around the real ordinary center `ω₀` the potential at zero
profiles times the shift (`H₀ h`), the resonant part `R`, the logarithm of
`H₀ h` and the real powers `h^c` are read at the real argument with ordinary
block and profiles taken from a point `y` of `ℝ^{k + r}` and state zero. On
the ball of radius `ρ₁` around `(ω₀, 0)` these readings are real analytic and
`H₀ h ≥ 1/4`.
Source: 10-terminal.tex:470-517.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint
open Hilbert16.BoxKernels (argOrdC argProfC baseBoxC mkArg mkArgC)

variable {k r : ℕ}

/-- The complex factor argument with ordinary block and profiles read from
`y` and state zero. -/
def readArgC (y : Space (k + r)) : ComplexSpace (k + r + 1) :=
  complexify (mkArg (fun l => y (Fin.castAdd r l)) (fun j => y (Fin.natAdd k j)) 0)

/-- The center `(ω₀, 0)` of the reading balls. -/
def readCenter (ω₀ : Space k) : Space (k + r) := Fin.append ω₀ 0

variable {f : ComplexSpace (k + r + 1) → ℂ} {a b : Fin r → ℚ} {ω₀ : Space k} {ρ₁ ρ₃ M C : ℝ}

namespace AnnularResidual

variable (Rd : AnnularResidual f a b (complexify ω₀) ρ₁ ρ₃ M C)

/-- The reading `H₀ h`. -/
def actRe (y : Space (k + r)) : ℝ :=
  (Rd.pot (zeroProfA (readArgC y))).re * (Rd.shift (readArgC y)).re

/-- The reading `R`. -/
def restRe (y : Space (k + r)) : ℝ := (Rd.rest (readArgC y)).re

/-- The reading `log (H₀ h)`. -/
def logActRe (y : Space (k + r)) : ℝ := Real.log (Rd.actRe y)

/-- The reading `h^c`. -/
def shPowRe (c : ℚ) (y : Space (k + r)) : ℝ :=
  (Rd.shift (readArgC y) ^ ((c : ℚ) : ℂ)).re

end AnnularResidual

end Hilbert16.PowerAnnuli
