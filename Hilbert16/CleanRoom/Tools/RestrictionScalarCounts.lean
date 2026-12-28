import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
/-! # Scalar names at paired calculation prefixes

A literal retest preserves the scalar count at every matched position.
Source: `05-elimination.tex:233–239,254–269`. -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source}

private theorem stores_at_step (E : Endpoint source) (i : ℕ) :
    Position.scalarStores (E.path.take i) = (E.atStep i).d := by
  by_cases lt : i < E.path.length
  · have eq : E.path[i]? = some E.path[i] := List.getElem?_eq_getElem lt
    rw [Endpoint.atStep, eq]
    exact Endpoint.scalarStores_before eq
  · rw [Endpoint.atStep, List.getElem?_eq_none (Nat.le_of_not_gt lt),
      List.take_of_length_le (Nat.le_of_not_gt lt)]
    exact E.scalarStores

private theorem no_first_store {skip : ℕ} (allowed : skip ≤ 1)
    (select : skip = 1 → D.instructions[0]? = some .select) :
    Position.scalarStores (D.path.take skip) = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp allowed with rfl | rfl
  · rfl
  · have read := select rfl
    unfold Endpoint.instructions at read
    cases path : D.path with
    | nil => simp [path] at read
    | cons q qs =>
      simp only [path, List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at read
      simp [Position.scalarStores, read, Instruction.scalarStores]

/-- The two primitive starts have equal counts, including the case
where the refined history first selects its reference clock. -/
theorem initial_slot_count (E D : Endpoint source) {skip : ℕ} (allowed : skip ≤ 1)
    (select : skip = 1 → D.instructions[0]? = some .select) :
    (E.atStep 0).d = (D.atStep (0+skip)).d := by
  rw [← stores_at_step, ← stores_at_step, Nat.zero_add]
  change 0 = Position.scalarStores (D.path.take skip)
  exact (no_first_store allowed select).symm

/-- The synchronized instruction lists add the same scalar names at every
paired prefix, including the endpoint after the last operation. -/
theorem Retention.StageReceipts.count_at {p : Retention E D} {skip : ℕ}
    (h : p.StageReceipts skip) (allowed : skip ≤ 1)
    (select : skip = 1 → D.instructions[0]? = some .select) (i : ℕ) :
    (E.atStep i).d = (D.atStep (i+skip)).d := by
  have pairs := List.forall₂_take i h
  have stores : Position.scalarStores (E.path.take i) =
      Position.scalarStores ((D.path.drop skip).take i) := by
    apply Position.scalarStores_steps
    apply pairs.imp
    rintro old new ⟨g, _, _, _, step⟩
    exact Retention.step.scalarStores g step
  rw [← stores_at_step, ← stores_at_step, Nat.add_comm i skip, List.take_add,
    Position.scalarStores_append, no_first_store allowed select, Nat.zero_add]
  exact stores

#print axioms initial_slot_count
#print axioms Retention.StageReceipts.count_at

end Hilbert16.CleanRoom
