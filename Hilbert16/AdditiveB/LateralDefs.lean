import Hilbert16.AdditiveB.ComparisonDefs
import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveResidualCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Comparison squares and truncated formal families of the residual coefficients

Away from the inner obstacle, the actual residual coefficients are compared with the
truncations of the formal residual series on squares about a working point whose
half-side is a fixed fraction of its modulus. On such a square the power term `κ / w` of
the transport operator is small against the imbalance, so every kernel step along a
horizontal chord, started on the side of the square in the damping direction of the
imbalance, is free of loss; the decay is measured by the horizontal distance to the
vertical sides.

The truncation of order `J` of the formal series is a family of residual coefficients.
It solves the transport equations up to a defect which, at fixed slow arguments, is a
polynomial in `h = 1 / w` whose coefficients below `J` vanish by the formal recursion.
The differences are bounded by a recursive bound with two forcing parts: one decaying
from the sides of the square (start values) and one constant (the defects).
Source: `06-additive.tex:262–272,475–493,562–694`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The closed square of half-side `P` about `w₀`. -/
def residualSquare (w₀ : ℂ) (P : ℝ) : Set ℂ :=
  {σ | |(σ - w₀).re| ≤ P ∧ |(σ - w₀).im| ≤ P}

/-- The horizontal distance from a point to the vertical sides of the square. -/
def residualSquareDepth (w₀ : ℂ) (P : ℝ) (σ : ℂ) : ℝ :=
  P - |(σ - w₀).re|

/-- The start of the horizontal chord of the square through `σ` in the damping direction of
the imbalance `Δ`: its left end for `Δ > 0`, its right end otherwise. -/
def residualSquareStart (w₀ : ℂ) (P : ℝ) (Δ : ℤ) (σ : ℂ) : ℂ :=
  ⟨if 0 < Δ then w₀.re - P else w₀.re + P, σ.im⟩

/-- State reservoirs of a radius `r`: `(r / 4) (1 + 2^{-k})`, from half the radius down to a
quarter; `residualReservoir T k` is the case `r = T.stateRadius`. -/
def residualStateReservoir (r : ℝ) (k : ℕ) : ℝ :=
  r / 4 * (1 + (1 / 2 : ℝ) ^ k)

/-- The truncation `Σ_{j<J} c_j h^j` as a polynomial in `h`. -/
def residualTruncation (c : ℕ → ℂ) (J : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range J, Polynomial.C (c j) * Polynomial.X ^ j

/-- The truncation of order `J` of the formal series of one kind as a family of residual
coefficients: at a point, the slow coefficients below `J` at the lateral arguments times the
powers of `exp (-log w)`. Its state derivatives are the slow partial sums. -/
def residualPartialFamily {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (c : AdditiveBFormalArray S) (kind : Bool) (J : ℕ) (upper : Bool) (q R : ℝ) :
    AdditiveResidualCoefficients S :=
  fun μ x => ∑ j ∈ Finset.range J,
    Complex.exp (-T.geometry.logarithm upper q R x.1.2.1) ^ j *
      c kind μ j (additiveBFormalArguments T.geometry S upper q R x)

/-- The transport defect of the truncation of order `J` of the formal transformation series at
one fast index, as a polynomial in `h = 1 / w` at fixed slow arguments: the derivative
`h (D_X - j)` of the truncation, plus the diagonal `Δ (1 + Z) + κ h` times it, minus the field
composed with the truncations, plus the drift product of the truncations.
Source: `06-additive.tex:262–272,475–493,562–604`. -/
def residualFormalDefect (S : AdditiveBSpec) (c : AdditiveBFormalArray S) (J : ℕ)
    (μ : AdditiveFastIndex S) (x : AdditiveBSlowArguments S) : Polynomial ℂ :=
  Polynomial.X * residualTruncation
      (fun j => formalEuler S (c true μ j) x - (j : ℂ) * c true μ j x) J +
    (Polynomial.C ((additiveImbalance S μ : ℂ) *
        (1 + formalProfiles S x (Fin.last S.slow.count))) +
      Polynomial.C (additiveFastPower S μ : ℂ) * Polynomial.X) *
      residualTruncation (fun j => c true μ j x) J -
    ringCompositionCoefficient (fun α => Polynomial.C (residualFormalTaylor S x α))
      (fun ν => residualTruncation (fun j => c true ν j x) J) μ +
    ringConvolutionCoefficient
      (fun ν => residualTruncation (fun j => formalStateDeriv S (c true ν j) x) J)
      (fun ν => residualTruncation (fun j => c false ν j x) J) μ

/-- The defect of the truncation of order `J` of the formal balanced drift at one fast index:
the truncated drift minus the field composed with the truncated transformation. -/
def residualFormalDriftDefect (S : AdditiveBSpec) (c : AdditiveBFormalArray S) (J : ℕ)
    (μ : AdditiveFastIndex S) (x : AdditiveBSlowArguments S) : Polynomial ℂ :=
  residualTruncation (fun j => c false μ j x) J -
    ringCompositionCoefficient (fun α => Polynomial.C (residualFormalTaylor S x α))
      (fun ν => residualTruncation (fun j => c true ν j x) J) μ

open Classical in
/-- The recursive bound of the differences of two coefficient families with forcing in both
components: as `residualDifferenceBound`, and the balanced drift entry of positive charge also
carries its own forcing `B0c μ`. Only strictly smaller indices are read.
Source: `06-additive.tex:262–272,594–664`. -/
def residualForcedDifferenceBound (S : AdditiveBSpec)
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ)
    (J cauchy B0 B0c β βc β' : AdditiveFastIndex S → ℝ) : AdditiveFastIndex S → ℝ × ℝ :=
  (wellFounded_lt (α := AdditiveFastIndex S)).fix fun μ rec =>
    let δ : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (rec ν h).1 else 0
    let δc : AdditiveFastIndex S → ℝ := fun ν => if h : ν < μ then (rec ν h).2 else 0
    (if additiveImbalance S μ ≠ 0 then
        J μ * (B0 μ + residualCompositionLinear S F β δ μ +
          (cauchy μ * residualDriftMajorant S δ βc μ + residualDriftMajorant S β' δc μ))
      else 0,
     if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
        B0c μ + residualCompositionLinear S F β δ μ else 0)

/-- The optimal truncation order at a point: `⌊‖w‖ / W⌋`. -/
def residualOptimalOrder (W : ℝ) (w : ℂ) : ℕ :=
  ⌊‖w‖ / W⌋₊

end Hilbert16.AdditiveB
