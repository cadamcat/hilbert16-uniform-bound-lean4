import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# Short and long passages of normalized power annuli

For annulus data `Du = A T u^m F(X)` with time power one, the state
normalized at the left end, `Y = u / u_L`, solves in `s = log(T / T_L)`
the equation `Y_s = b e^s Y^m F(Y_L ⊙ e^{a s} Y^β)` with the left
coefficient `b = A T_L u_L^{m-1}` and the left profiles `Y_L`. Two letter
families represent the subarcs with bounded coefficient and bounded state
ratio:

* short passages, of bounded logarithmic length: one bounded analytic
  operation per ball of a finite cover of the compact set of realized
  arguments, read with the zero ordinary kernel;
* long passages, of large logarithmic length: the coefficient `b e^s` and
  every profile with nonzero time power are endpoint layers and the
  pure-state profiles are ordinary arguments, so after trims of a fixed
  logarithmic length at both ends the passage is the zero-base regular
  one-rate model.

This file fixes the quantities and classes; the covers are in `EngineCovers`.
Source: 10-terminal.tex:76-95, 160-194, 386-398, 430-468.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The prepared state at a point of a trajectory of a field. -/
def stateAt (P : ScalarIdentityPiece A) (V : PolynomialVectorField) (z : Plane) : ℝ :=
  (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).2

/-- The normalized coefficient `A T u^(m-1)` of annulus data with time power
one at a point of a trajectory. -/
def coefAt {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε)
    (V : PolynomialVectorField) (z : Plane) : ℝ :=
  N.amplitude (A.parameter V) * clockAt P V z * stateAt P V z ^ (N.statePower - 1)

/-- The class of subarcs with bounded logarithmic length, bounded coefficient
at both ends and bounded state ratio. -/
def ShortClass {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε) (Λ B R : ℝ)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ) : Prop :=
  logLength P V curve start finish ≤ Λ ∧
    |coefAt N V (curve start)| ≤ B ∧ |coefAt N V (curve finish)| ≤ B ∧
    R⁻¹ ≤ stateAt P V (curve finish) / stateAt P V (curve start) ∧
    stateAt P V (curve finish) / stateAt P V (curve start) ≤ R

/-- The class of subarcs with large logarithmic length, bounded coefficient at
both ends and bounded state ratio. -/
def LongClass {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε) (Λ₀ B R : ℝ)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ) : Prop :=
  Λ₀ ≤ logLength P V curve start finish ∧
    |coefAt N V (curve start)| ≤ B ∧ |coefAt N V (curve finish)| ≤ B ∧
    R⁻¹ ≤ stateAt P V (curve finish) / stateAt P V (curve start) ∧
    stateAt P V (curve finish) / stateAt P V (curve start) ≤ R

end Hilbert16.PowerAnnuli
