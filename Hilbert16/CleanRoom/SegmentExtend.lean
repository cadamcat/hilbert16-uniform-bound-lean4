import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # Concatenation of segments of one calculation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Read a change over equal flag and free counts. -/
def Change.cast {m k m' k' : ℕ} (hm : m = m') (hk : k = k') (c : Change m k) : Change m' k' := by
  subst hm
  subst hk
  exact c

theorem Change.flatMap_cast {m k m' k' : ℕ} (hm : m = m') (hk : k = k') (cs : List (Change m k)) :
    (cs.map (Change.cast hm hk)).flatMap Change.instructions = cs.flatMap Change.instructions := by
  subst hm
  subst hk
  have same : Change.cast (rfl : m = m) (rfl : k = k) = id := funext fun _ => rfl
  rw [same, List.map_id]

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Segment

variable {X I E E' : Endpoint source}

/-- Continue a segment by a further segment of the same calculation
which starts at its end. The retention and clock of the first segment
are kept. Source: `05-elimination.tex:35–58,254–262,653–673`. -/
def extend (V : Segment X I E) (S : Segment E E E') : Segment X I E' where
  retention := V.retention
  clock := V.clock
  initial := V.initial
  earlier := V.earlier.trans S.earlier
  sameFlag := V.sameFlag.trans S.sameFlag
  sameFree := V.sameFree.trans S.sameFree
  changes := V.changes ++ S.changes.map (Change.cast V.sameFlag.symm V.sameFree.symm)
  expands := by
    rw [List.flatMap_append, ← List.append_assoc, V.expands, Change.flatMap_cast]
    exact S.expands

/-- A continuation which neither retests nor reindexes its start. -/
def Plain (S : Segment E E E') : Prop :=
  S.retention = Retention.identity E ∧ S.clock = id

variable (V : Segment X I E) (S : Segment E E E')

theorem extend_changes :
    (V.extend S).changes = V.changes ++ S.changes.map (Change.cast V.sameFlag.symm V.sameFree.symm) :=
  rfl

theorem extend_atStart : (V.extend S).atStart = V.atStart ∘ S.atStart :=
  Endpoint.inputAt_trans V.earlier S.earlier

theorem extend_input : (V.extend S).input = V.input ∘ S.atStart := by
  funext x
  change V.retention.project ((V.extend S).atStart x) = V.retention.project (V.atStart (S.atStart x))
  rw [extend_atStart]
  rfl

theorem extend_index : (V.extend S).index = V.index ∘ E.indexAt E' S.earlier := by
  funext a
  change V.clock (I.indexAt E' (V.earlier.trans S.earlier) a) =
    V.clock (I.indexAt E V.earlier (E.indexAt E' S.earlier a))
  rw [Endpoint.indexAt_trans]
  rfl

variable {S}

theorem Plain.input (plain : S.Plain) : S.input = S.atStart := by
  funext x
  unfold Segment.input
  rw [plain.1]
  exact Retention.identity_project E _

theorem Plain.index (plain : S.Plain) : S.index = E.indexAt E' S.earlier := by
  funext a
  unfold Segment.index
  rw [plain.2]
  rfl

theorem Plain.oldNode (plain : S.Plain) (j : Fin E.m) : S.oldNode j = Fin.cast S.sameFlag j := by
  unfold Segment.oldNode
  rw [plain.1]
  rfl

theorem Plain.oldFree (plain : S.Plain) (j : Fin E.k) : S.oldFree j = Fin.cast S.sameFree j := by
  unfold Segment.oldFree
  rw [plain.1]
  rfl

variable {V}

/-- An exact hit followed by a plain exact hit is an exact hit of the
concatenation, through the same composed map.
Source: `05-elimination.tex:35–48,383–400,618–649`. -/
theorem Hits.extend (hV : V.Hits) (hS : S.Hits) (plain : S.Plain) : (V.extend S).Hits := by
  have hin : (V.extend S).input = V.input ∘ S.input := by
    rw [extend_input, plain.input]
  have hindex : (V.extend S).index = V.index ∘ S.index := by
    rw [extend_index, plain.index]
  refine
    { slots := hV.slots.trans hS.slots
      analytic := ?_
      inside := ?_
      current := ?_
      explicit := ?_
      values := ?_
      strict := ?_
      exact_hit := ?_ }
  · rw [hin]
    exact hV.analytic.comp hS.analytic hS.inside
  · rw [hin]
    exact hV.inside.comp hS.inside
  · intro x hx i
    rw [hin]
    have node : S.oldNode (V.oldNode i) = (V.extend S).oldNode i := by
      rw [plain.oldNode]
      exact Fin.ext rfl
    rw [← node, hS.current x hx (V.oldNode i)]
    exact hV.current (S.input x) (hS.inside hx) i
  · intro x hx j
    rw [hin]
    have free : S.oldFree (V.oldFree j) = (V.extend S).oldFree j := by
      rw [plain.oldFree]
      exact Fin.ext rfl
    rw [← free]
    exact (hV.explicit (S.input x) (hS.inside hx) j).trans (hS.explicit x hx (V.oldFree j))
  · intro i x hx
    rw [hin]
    have slot : S.outputSlot (V.outputSlot i hV.slots) hS.slots =
        (V.extend S).outputSlot i (hV.slots.trans hS.slots) := by
      apply Fin.ext
      change (S.retention.slot (V.outputSlot i hV.slots)).val = (V.retention.slot i).val
      rw [plain.1]
      rfl
    rw [← slot, hS.values (V.outputSlot i hV.slots) x hx]
    exact hV.values i (S.input x) (hS.inside hx)
  · rw [hindex]
    exact hV.strict.comp hS.strict
  · intro a
    rw [hin, hindex]
    change V.input (S.input (E'.anchors.point a)) = X.anchors.point (V.index (S.index a))
    rw [hS.exact_hit a, hV.exact_hit]

end Segment

#print axioms Segment.extend
#print axioms Segment.extend_input
#print axioms Segment.extend_index
#print axioms Segment.Hits.extend

end Hilbert16.CleanRoom
