import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawPrefixSupport
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
/-!
# Finite original inputs of one analytic raw source

Only the actual base and colored factor occurrences of one label are
retained, all at one determination on one supplied domain.
Source: `04-calculus.tex:95–109,245–313,623–652`.
-/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A single source requires only its finite original input occurrences.
Terminal labels require none, and zero prefixes require only the base tuple.
Every retained occurrence uses the same supplied determination. -/
structure AnalyticRawEvaluationInputs (A : PacketTuple C s) (sign : Bool)
    (α : PacketLabel m) (D : Set ℂ) (input : ℂ → ComplexSpace (n + k)) (lift : Tag) where
  base : α.1.val ≠ m → ∀ i,
    LiftedEvaluation ((A.core i).raw sign ⟨α.1, 0⟩) D input
  base_lift : ∀ h i, (base h i).lift = lift
  factor : α.1.val ≠ m → α.2 ≠ 0 →
    ∀ (p : RawPrefixTaylorIndex A sign α.1 α.2) (q : Fin p.1.val.length),
      LiftedEvaluation ((A.core (p.2.val q)).raw sign
        ⟨α.1, exponentCoordinates α.1.val (p.1.val.get q)⟩) D input
  factor_lift : ∀ h hz p q, (factor h hz p q).lift = lift

end Hilbert16.AnalyticOperations
