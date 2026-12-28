import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# Readings of the linearized clock form along curves

The clock `θ = log τ + H / b̄`, the damping rate `c = B |b̄|`, the clock
length and damped clock of a subarc, the realized profiles
`Y_j = b_j exp(r_j θ)` and the linear state along a curve.
Source: 10-terminal.tex:220–245.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

namespace SimpleZeroForm

variable (Fm : SimpleZeroForm N)

/-- The clock `θ = log τ + H / b̄` along a curve. -/
def clockAt (V : PolynomialVectorField) (curve : ℝ → Plane) (s : ℝ) : ℝ :=
  Real.log (chartAlong P V curve s).1 +
    Fm.pot (boxArg N (A.parameter V) (chartAlong P V curve s)) /
      Fm.bbar (boxArg N (A.parameter V) (chartAlong P V curve s))

/-- The damping rate `c = B |b̄|` along a curve. -/
def rateAt (V : PolynomialVectorField) (curve : ℝ → Plane) (s : ℝ) : ℝ :=
  N.amplitude (A.parameter V) * |Fm.bbar (boxArg N (A.parameter V) (chartAlong P V curve s))|

/-- The clock length `L` of a subarc. -/
def lengthOf (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ) : ℝ :=
  |Fm.clockAt V curve finish - Fm.clockAt V curve start|

/-- The damped clock `W = c L` of a subarc. -/
def weightOf (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ) : ℝ :=
  Fm.rateAt V curve start * Fm.lengthOf V curve start finish

/-- The realized profiles `Y_j = b_j exp(r_j θ)` along a curve. -/
def profAt (V : PolynomialVectorField) (curve : ℝ → Plane) (s : ℝ) : Space N.profiles.count :=
  fun j => N.profiles.coefficient j (A.parameter V) *
    Real.exp ((N.profiles.clockPower j : ℝ) * Fm.clockAt V curve s)

/-- The linear state `v = ψ` along a curve. -/
def linAt (V : PolynomialVectorField) (curve : ℝ → Plane) (s : ℝ) : ℝ :=
  Fm.lin (boxArg N (A.parameter V) (chartAlong P V curve s))

end SimpleZeroForm

end Hilbert16.BoxKernels
