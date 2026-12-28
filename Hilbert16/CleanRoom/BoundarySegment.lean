import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
/-! # The segment determined by a chronological boundary

Truncate the list of changes and use the actual stage at the resulting
instruction count. The initial retention and its clock are unchanged.
The suffix map identifies the input at the boundary with the input
of the full segment.
Source: `05-elimination.tex:48–58,254–262,413–418,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  (C : Segment X I E)

theorem earlier_stage (j : ℕ) : I.Earlier (C.stage j) :=
  C.earlier.atStep_after (Nat.le_add_right _ _) (C.boundary_le j)

theorem stage_earlier (j : ℕ) : (C.stage j).Earlier E :=
  E.atStep_earlier _

theorem stage_instructions (j : ℕ) :
    I.instructions ++ (C.changes.take j).flatMap Change.instructions = (C.stage j).instructions := by
  let a := I.instructions ++ (C.changes.take j).flatMap Change.instructions
  let b := (C.changes.drop j).flatMap Change.instructions
  have split : E.instructions = a ++ b := by
    unfold a b
    rw [List.append_assoc, ← List.flatMap_append, List.take_append_drop, C.expands]
  rw [stage, E.atStep_instructions (C.boundary_le j), split, show C.boundary j = a.length by
    simp only [a, boundary, List.length_append], List.take_left]

def atBoundary (j : ℕ) : Segment X I (C.stage j) where
  retention := C.retention
  clock := C.clock
  initial := C.initial
  earlier := C.earlier_stage j
  sameFlag := (C.earlier_stage j).current.choose.symm
  sameFree := (Endpoint.inputAt_free (C.earlier_stage j)).choose
  changes := C.changes.take j
  expands := C.stage_instructions j

theorem atBoundary_unique (j : ℕ) (B : Segment X I (C.stage j))
    (retain : B.retention = C.retention) (clock : B.clock = C.clock)
    (steps : B.changes = C.changes.take j) : B = C.atBoundary j := by
  obtain ⟨retention, time, initial, earlier, flag, free, changes, expands⟩ := B
  dsimp only at retain clock steps
  subst retention time changes
  rfl

theorem atBoundary_read (j : ℕ) (x : Space (E.n + E.k)) :
    (C.atBoundary j).atStart ((C.stage j).inputAt E (C.stage_earlier j) x) = C.atStart x :=
  (congrFun (Endpoint.inputAt_trans (C.earlier_stage j) (C.stage_earlier j)) x).symm

theorem atBoundary_input (j : ℕ) (x : Space (E.n + E.k)) :
    (C.atBoundary j).input ((C.stage j).inputAt E (C.stage_earlier j) x) = C.input x :=
  congrArg C.retention.project (C.atBoundary_read j x)

theorem atBoundary_index (j i : ℕ) :
    (C.atBoundary j).index ((C.stage j).indexAt E (C.stage_earlier j) i) = C.index i :=
  congrArg C.clock ((congrFun (Endpoint.indexAt_trans (C.earlier_stage j) (C.stage_earlier j)) i).symm)

theorem through_atBoundary (j : ℕ) : C.throughPrefix (C.atBoundary j) :=
  ⟨C.stage_earlier j, fun i => ⟨(C.stage_earlier j).inside _ (E.anchors.admissible i),
    C.atBoundary_input j _⟩⟩

/-- At an exact hit the computed prefix needs only the layout and its
numerical bounds at the transported point. -/
theorem completed_of_layout {D : PrefixData I} {ρ : ℕ → ℝ} {order : ℕ}
    (j : ℕ) (hits : C.Hits) (L : Layout (C.atBoundary j) e r)
    (records : List.ofFn L.records = D.recordOrder (C.structuralIndex j))
    (extra : List.ofFn L.exogenous = D.exogenousOrder (C.structuralIndex j))
    (bounds : L.forwardAt ((C.stage j).indexAt E (C.stage_earlier j))
      (fun a l => C.hitAt (C.stage j) (C.stage_earlier j) a (L.perm (Fin.castAdd X.k l)))
      (C.hitScale ρ) order (D.powers (C.structuralIndex j))) :
    C.Completed j ρ order D := by
  obtain ⟨tail, through⟩ := C.through_atBoundary j
  exact ⟨C.atBoundary j, tail, rfl, rfl, rfl, through, e, r, L,
    Eventually.of_forall (L.assemble_transport tail rfl hits (fun _ => C.atBoundary_input j _)),
    records, extra, bounds⟩

#print axioms atBoundary
#print axioms atBoundary_unique
#print axioms through_atBoundary
#print axioms atBoundary_index
#print axioms completed_of_layout

end Hilbert16.CleanRoom.Segment
