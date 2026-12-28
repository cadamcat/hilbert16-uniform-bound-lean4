import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.SourceTuples
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Source tuples with loose evaluations

Finitely many inputs on one flag, each evaluated from one source by a loose
evaluation map. Source: 04-calculus.tex:95–127,356–402.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Finitely many inputs on one flag with loose evaluations from one source. -/
structure LooseSourceTuple (C : PacketCore Tag F n b) (s : ℕ) extends PacketTuple C s where
  evaluationMap : ∀ i : Fin s, LooseEvaluationMap C (core i)

/-- A source tuple is a loose source tuple. -/
def SourcePacketTuple.toLoose {C : PacketCore Tag F n b} {s : ℕ}
    (A : SourcePacketTuple C s) : LooseSourceTuple C s :=
  { A.toPacketTuple with evaluationMap := fun i => (A.evaluationMap i).toLoose }

end Hilbert16.Blueprint
