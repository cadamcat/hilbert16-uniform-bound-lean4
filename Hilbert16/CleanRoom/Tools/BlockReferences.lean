import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The references of a block

The reference records of a block are the inputs of its start which it does not
retain from the old chart, in a fixed order. Every block has them.
Source: `05-elimination.tex:636–649,870–877`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Every block has references: the inputs of its start outside the retained
positions, in a fixed order. -/
theorem Segment.exists_references {X I V : Endpoint source} (B : Segment X I V) :
    ∃ (r : ℕ) (refs : Fin r ↪ Fin (I.n + I.k)), References B refs := by
  classical
  let S := {j : Fin (I.n + I.k) // j ∉ range B.retention.position}
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  refine ⟨Fintype.card S, e.symm.toEmbedding.trans (Function.Embedding.subtype _), fun j => ?_⟩
  constructor
  · rintro ⟨i, rfl⟩
    exact (e.symm i).2
  · intro hj
    exact ⟨e ⟨j, hj⟩, congrArg Subtype.val (e.symm_apply_apply ⟨j, hj⟩)⟩

#print axioms Segment.exists_references

end Hilbert16.CleanRoom
