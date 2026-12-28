import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# The weight of the logarithmic-power annulus

For annulus data `Du = A T u F(X)` (time power one, state power one) the
weight `w₀ = |A| T` is the absolute value of the normalized coefficient.
Source: 10-terminal.tex:418-428.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The weight `w₀ = |A| T` of annulus data at a point of the piece. -/
def logPowerWeight {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε)
    (x : Space (a + 2)) : ℝ :=
  |N.amplitude (fun j => x (Fin.castAdd 2 j))| * (P.coordinate x).1

/-- The weight at a point of a trajectory of a field. -/
def weightAt {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε)
    (V : PolynomialVectorField) (z : Plane) : ℝ :=
  logPowerWeight N (Fin.append (A.parameter V) (planeCoordinates z))

/-- For time power one and state power one the coefficient is `A T`, of
absolute value the weight. -/
theorem abs_coefAt_log {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε)
    (hm : N.statePower = 1) (V : PolynomialVectorField) (z : Plane)
    (hx : Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region) :
    |coefAt N V z| = weightAt N V z := by
  have hT := P.positive_clock _ hx
  unfold coefAt weightAt logPowerWeight clockAt stateAt
  rw [hm, append_castAdd_param]
  simp only [sub_self, zpow_zero, mul_one, abs_mul, abs_of_pos hT]

end Hilbert16.PowerAnnuli
