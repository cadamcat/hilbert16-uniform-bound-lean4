import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.AnnulusFramed
import Hilbert16.TerminalModels.AnnulusSmallPart
/-! # Basic quantities of a monomial annulus

Generators at a point, the Euler logarithmic rate of the state, the resonant
rate, and points of bounded cells.
Source: 09-subdivision.tex:233–254,556–650.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Generator `j` of an annulus at a point of the piece. -/
def annulusGen {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (x : Space (a + 2)) (j : Fin N.profiles.count) : ℝ :=
  N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 (P.coordinate x).2 j

/-- The Euler logarithmic rate of the state of an annulus:
`A τ^λ z^(m-1) F(X)`, the scalar divided by the state. -/
def annulusStateRate {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (x : Space (a + 2)) : ℝ :=
  N.amplitude (fun i => x (Fin.castAdd 2 i)) *
    Real.rpow (P.coordinate x).1 (N.clockPower : ℝ) *
    (P.coordinate x).2 ^ (N.statePower - 1) *
    N.factor.value (fun i => x (Fin.castAdd 2 i))
      (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 (P.coordinate x).2) 0

/-- The resonant rate `-λ / (m - 1)`: a weighted state `z τ^(λ/(m-1))` is
stationary at this rate. -/
def annulusResonantRate {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) : ℝ :=
  -(N.clockPower : ℝ) / ((N.statePower : ℝ) - 1)

/-- The annulus stays a fixed distance away from the state-rate resonance
(relevant only for state power different from one and nonzero clock power). -/
def annulusNonResonant {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (κ : ℝ) : Prop :=
  N.statePower ≠ 1 → N.clockPower ≠ 0 →
    ∀ x ∈ P.region, κ ≤ |annulusStateRate N x - annulusResonantRate N|

/-- A point whose clock and state lie within the ratio `Λ` above the
parameter-only values `τ₀`, `z₀`. -/
def CellBounds (P : ScalarIdentityPiece A) (Λ : ℝ) (τ₀ z₀ : Space a → ℝ)
    (x : Space (a + 2)) : Prop :=
  0 < τ₀ (fun i => x (Fin.castAdd 2 i)) ∧ 0 < z₀ (fun i => x (Fin.castAdd 2 i)) ∧
    τ₀ (fun i => x (Fin.castAdd 2 i)) ≤ (P.coordinate x).1 ∧
    (P.coordinate x).1 ≤ Λ * τ₀ (fun i => x (Fin.castAdd 2 i)) ∧
    z₀ (fun i => x (Fin.castAdd 2 i)) ≤ (P.coordinate x).2 ∧
    (P.coordinate x).2 ≤ Λ * z₀ (fun i => x (Fin.castAdd 2 i))

end Hilbert16.TerminalModels
