import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.CoarseBlockClauses
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
/-! # The unchanged comparison keeps its added inputs after the front run

The unchanged comparison adds no input, so each of its corrections after the
front run keeps the inputs which it adds.
Source: `04-calculus.tex:1131–1132`, `05-elimination.tex:383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The unchanged comparison keeps the added inputs at every correction: it
adds none. -/
theorem Retention.identity_lateCorrectionsKeep (X : Endpoint source) :
    (Retention.identity X).LateCorrectionsKeep := by
  intro c _ _ a
  refine ⟨fun l _ _ h => absurd h (by omega), fun j _ _ hj => ?_⟩
  have hk : (X.atStep c).k = X.k := (X.atStep_counts c).2
  exact (hj ⟨j.val, hk ▸ j.isLt⟩ rfl).elim

/-- The unchanged comparison holds its added inputs along every clock: it adds
none. -/
theorem Retention.identity_lateAddedAlong (X : Endpoint source) (clock : ℕ → ℕ) :
    (Retention.identity X).LateAddedAlong clock := by
  intro W h _
  refine Eventually.of_forall fun a => ⟨fun l _ _ hl => absurd hl (by omega), fun j _ _ hj => ?_⟩
  have hk : W.k = X.k := h.counts.2
  exact (hj ⟨j.val, hk ▸ j.isLt⟩ rfl).elim

#print axioms Retention.identity_lateCorrectionsKeep
#print axioms Retention.identity_lateAddedAlong

end Hilbert16.CleanRoom
