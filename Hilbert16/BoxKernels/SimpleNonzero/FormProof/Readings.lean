import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Basic
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Data
import Hilbert16.BoxKernels.SimpleZero.FormProof.BranchData
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
/-!
# Real readings of the additive action data of a root branch

The shift `h`, the base value `H₀ = H(ω, 0)` and the resonant part `R` of a
root branch are read as the real parts of the complex data at real factor
arguments.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε} {ρ₁ ρ₂ ρ₃ M₁ C₁ M₂ C₂ : ℝ}
variable {ω₀ : Space N.factor.ordinaryCount} {ζ₀ : ℝ}

namespace NonzeroLinearization

variable {L : ZeroLinearization N.factor.field.value N.profiles.clockPower (complexify ω₀) ζ₀
  ρ₁ ρ₂ M₁ C₁}
variable (Z : NonzeroLinearization N.factor.field.value N.profiles.clockPower N.clockPower
  (complexify ω₀) L.root L.lin ρ₁ ρ₃ M₂ C₂)

/-- The real shift reading `h`. -/
def rShift (w : Space (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ :=
  (Z.shift (complexify w)).re

/-- The real base reading `H₀ = H(ω, 0)`. -/
def rBase (w : Space (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ :=
  (Z.pot (zeroProfC (complexify w))).re

/-- The real resonant part `R`. -/
def rRest (w : Space (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ :=
  (Z.rest (complexify w)).re

end NonzeroLinearization

end Hilbert16.BoxKernels
