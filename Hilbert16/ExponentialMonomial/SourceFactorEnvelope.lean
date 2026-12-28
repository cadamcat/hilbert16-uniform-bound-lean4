import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
/-! # Actual value and jet envelopes for source coefficients -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The actual logarithmic bounds on the independent subjets of a formula.
Source: 04-calculus.tex:356–367,407–452. -/
def formulaSubJetLogBound (f : PacketFormula C)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
    (word : List (ComplexDerivativeSlot (n + k))) (G : ℝ) : Prop :=
  ∀ u, u.Sublist word → logPlusNorm (complexIndependentJet u (f.eval v) x) ≤ G

/-- Record precisely the subjets and exponential values occurring as
coefficients in the finite source expansion. Exponential values have their
own bound: a logarithmic bound on the exponent alone does not supply it.
Unsupported input constructors contribute no source-expansion terms.
Source: 04-calculus.tex:315–367,407–452. -/
def formulaSourceEnvelope (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (x : ComplexSpace (n + k)) (word : List (ComplexDerivativeSlot (n + k)))
    (G : ℝ) : PacketFormula C → Prop
  | .constant _ => True
  | .coordinate _ => True
  | .atom _ => True
  | .add f g => formulaSourceEnvelope v x word G f ∧ formulaSourceEnvelope v x word G g
  | .mul f g => formulaSourceEnvelope v x word G f ∧ formulaSourceEnvelope v x word G g ∧
      formulaSubJetLogBound f v x word G ∧ formulaSubJetLogBound g v x word G
  | .exp f => formulaSourceEnvelope v x word G f ∧ formulaSubJetLogBound f v x word G ∧
      logPlusNorm (Complex.exp (f.eval v x)) ≤ G
  | .inv _ => True
  | .differentiate _ _ => True

end Hilbert16.ExponentialMonomial
