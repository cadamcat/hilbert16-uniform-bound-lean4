import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# End weights of subarcs of logarithmic-power annuli
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint
open Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The smaller end weight of a subarc. -/
def weightLo {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ) : ℝ :=
  min (weightAt N V (curve start)) (weightAt N V (curve finish))

/-- The larger end weight of a subarc. -/
def weightHi {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ) : ℝ :=
  max (weightAt N V (curve start)) (weightAt N V (curve finish))

end Hilbert16.PowerAnnuli
