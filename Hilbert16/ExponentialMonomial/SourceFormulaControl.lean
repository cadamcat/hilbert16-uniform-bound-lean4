import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.SourceFactorEnvelope
/-! # Joint jet and source-coefficient control of finite formulas -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- The actual formula jets and all coefficients required by its source
expansion obey the same logarithmic envelope. The exponential values within
that source envelope are explicit, independent obligations.
Source: 04-calculus.tex:315–367,407–452. -/
def sourceFormulaControl {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (f : PacketFormula C)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
    (word : List (ComplexDerivativeSlot (n + k))) (G : ℝ) : Prop :=
  formulaSubJetLogBound f v x word G ∧ formulaSourceEnvelope v x word G f

end Hilbert16.ExponentialMonomial
