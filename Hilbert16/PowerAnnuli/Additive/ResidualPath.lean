import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualForm
import Hilbert16.PowerAnnuli.AnnularDiagonal
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# The residual along actual paths of large-weight annuli

Along an actual path of annulus data with time power one and state power one
whose realized factor arguments stay in the base box of residual data, put
`w₀ = |A| T`, `H₀ = H(ω, 0)`, `w = w₀ H₀ h`, `γ = w₀ R`, `v = log u` and, from
a reference time `s₀`, the residual `z = v - v(s₀) - κ (w + γ log (w / w(s₀)) - w(s₀))`
with `κ` the sign of `A`. Then `γ` is constant, the action `A(w) = w + γ log w`
has derivative `|A| τ' F⁰`, the residual has derivative `κ |A| τ' (F - F⁰)`,
and in the action clock it solves `z_w = κ G(ω, (Y, Ẽ), γ / w, z)` with the
residual field `G`.
Source: 10-terminal.tex:470-517.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC baseBoxC mkArg mkArgC)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/-- The realized complex factor argument of annulus data at a chart point
(state slot zero). -/
def annArgC (N : AnnulusData P ε) (p : Space a) (y : Plane) :
    ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1) :=
  complexify (mkArg (N.factor.ordinary p) (N.profiles.value p y.1 y.2) 0)

/-- The sign `κ` of the amplitude of a field. -/
def ampSign (N : AnnulusData P ε) (V : PolynomialVectorField) : ℝ :=
  if 0 < N.amplitude (A.parameter V) then 1 else -1

variable (N : AnnulusData P ε) {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}

/-- Residual data of annulus data around a real ordinary center. -/
abbrev AnnResidual (N : AnnulusData P ε) (ω₀ : Space N.factor.ordinaryCount) (ρ₁ ρ₃ M C : ℝ) :=
  AnnularResidual N.factor.field.value N.profiles.clockPower N.profiles.statePower
    (complexify ω₀) ρ₁ ρ₃ M C

variable {N} (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)

/-- The realized argument along a curve. -/
def argAt (N : AnnulusData P ε) (V : PolynomialVectorField) (curve : ℝ → Plane) (s : ℝ) :
    ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1) :=
  annArgC N (A.parameter V) (chartAlong P V curve s)

/-- The factor `F` at the realized argument. -/
def factorRe (N : AnnulusData P ε) (V : PolynomialVectorField) (curve : ℝ → Plane) (s : ℝ) : ℝ :=
  (factorAt N.factor.field.value (argAt N V curve s)).re

/-- The pure part `F⁰` at the realized argument. -/
def diagRe (N : AnnulusData P ε) (V : PolynomialVectorField) (curve : ℝ → Plane) (s : ℝ) : ℝ :=
  (diagInput N.factor.field.value N.profiles.statePower (argAt N V curve s)).re

namespace AnnularResidual

/-- The action clock `w = |A| T H₀ h`. -/
def wAt (V : PolynomialVectorField) (curve : ℝ → Plane) (s : ℝ) : ℝ :=
  |N.amplitude (A.parameter V)| * (chartAlong P V curve s).1 *
    (Rd.pot (zeroProfA (argAt N V curve s))).re * (Rd.shift (argAt N V curve s)).re

/-- The invariant `γ = |A| T R`. -/
def gammaAt (V : PolynomialVectorField) (curve : ℝ → Plane) (s : ℝ) : ℝ :=
  |N.amplitude (A.parameter V)| * (chartAlong P V curve s).1 * (Rd.rest (argAt N V curve s)).re

/-- The residual from the reference time `s₀`. -/
def zAt (V : PolynomialVectorField) (curve : ℝ → Plane) (s₀ s : ℝ) : ℝ :=
  Real.log (chartAlong P V curve s).2 - Real.log (chartAlong P V curve s₀).2 -
    ampSign N V * (Rd.wAt V curve s + Rd.gammaAt V curve s₀ *
      Real.log (Rd.wAt V curve s / Rd.wAt V curve s₀) - Rd.wAt V curve s₀)

end AnnularResidual

/-- An actual path segment of a field of degree at most `d` in the piece whose
realized arguments stay in the base box of the residual data, with small
profiles. -/
structure ResidualPath (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (V : PolynomialVectorField)
    (curve : ℝ → Plane) (start finish : ℝ) : Prop where
  degree : V.DegreeLE d
  solution : ∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s
  region : ∀ s ∈ Icc start finish, Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region
  box : ∀ s ∈ Icc start finish, argAt N V curve s ∈ baseBoxC (complexify ω₀) ρ₁
  small : ∀ s ∈ Icc start finish, ‖argProfC (argAt N V curve s)‖ < min ρ₃ (1 / 2) / C

end Hilbert16.PowerAnnuli
