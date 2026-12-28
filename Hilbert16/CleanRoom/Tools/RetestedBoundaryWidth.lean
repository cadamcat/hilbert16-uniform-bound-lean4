import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.FreeInsertionChanges
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionThicknessAdmission
import Hilbert16.CleanRoom.Tools.RestrictionThicknessEquation
import Hilbert16.CleanRoom.Tools.RetestedRecordBoundaries
/-! # The width used at a matched record boundary

The literal store of a regrouped width identifies the regular
width on the paired stage. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:233–269,636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E J K : Endpoint source} {p : Retention E K} {s : ℕ → ℕ}

private theorem Segment.instruction_at_boundary (B : Segment X I E) {i : ℕ} {c : Change I.m I.k}
    (read : B.changes[i]? = some c) {instr : Instruction} (head : c.instructions[0]? = some instr) :
    E.instructions[B.boundary i]? = some instr := by
  have length := (List.getElem?_eq_some_iff.mp head).1
  rw [B.instruction_inside read le_rfl (by rw [B.boundary_succ read]; omega),Nat.sub_self]
  exact head

set_option backward.isDefEq.respectTransparency false in
/-- The actual preceding stages and retained width are determined
by the matched first store and its recorded boundary. -/
theorem Retention.StageReceipts.matched_boundary_width {skip : ℕ} (receipt : p.StageReceipts skip)
    (B : Segment X I E) (C : Segment X J K)
    (offset : J.path.length = I.path.length + skip)
    (pairs : List.Forall₂ (FreeRetestedChange source) B.changes C.changes)
    {i : ℕ} {c : Change I.m I.k} {c' : Change J.m J.k}
    (old : B.changes[i]? = some c) (new : C.changes[i]? = some c')
    (w : StageWidth (B.stage i))
    {d n M K' : ℕ} (v : Width d n M K')
    (head : c.instructions[0]? = some (.absorb w.formula))
    (head' : c'.instructions[0]? = some (.absorb v.formula)) :
    ∃ (g : Retention (B.stage i) (C.stage i)) (s : ℕ → ℕ),
      g.SameStage s ∧ p.sameInsertion g ∧ HEq (g.raiseWidth w) v := by
  have boundary := (B.retested_record_boundary C pairs i).1
  have same : B.boundary i + skip = C.boundary i := by omega
  have oldStore := B.instruction_at_boundary old head
  have newStore := C.instruction_at_boundary new head'
  have inside : B.boundary i < E.path.length := by
    simpa only [Endpoint.instructions,List.length_map] using (List.getElem?_eq_some_iff.mp oldStore).1
  unfold Segment.stage
  rw [← same] at newStore ⊢
  exact receipt.matched_width_at_store inside w v oldStore newStore

set_option backward.isDefEq.respectTransparency false in
/-- The matched first store transports the regularity of the width
on the preceding stage. -/
theorem Retention.StageReceipts.retested_boundary_width {skip : ℕ} (receipt : p.StageReceipts skip)
    (B : Segment X I E) (C : Segment X J K)
    (offset : J.path.length = I.path.length + skip)
    (pairs : List.Forall₂ (FreeRetestedChange source) B.changes C.changes)
    {i : ℕ} {c : Change I.m I.k} {c' : Change J.m J.k}
    (old : B.changes[i]? = some c) (new : C.changes[i]? = some c')
    (w : StageWidth (B.stage i)) (regular : w.Regular (B.stage i))
    {d n M K' : ℕ} (v : Width d n M K')
    (head : c.instructions[0]? = some (.absorb w.formula))
    (head' : c'.instructions[0]? = some (.absorb v.formula)) :
    ∃ u : StageWidth (C.stage i), HEq u v ∧ u.Regular (C.stage i) := by
  obtain ⟨g,s,same,_,width⟩ := receipt.matched_boundary_width B C offset pairs old new w v head head'
  exact ⟨g.raiseWidth w,width,same.raise_width_regular w regular⟩

set_option backward.isDefEq.respectTransparency false in
theorem Retention.chronological.retested_boundary_width (chron : p.chronological s)
    (B : Segment X I E) (C : Segment X J K)
    (aligned : J.path.length + E.path.length = K.path.length + I.path.length)
    (pairs : List.Forall₂ (FreeRetestedChange source) B.changes C.changes)
    {i : ℕ} {c : Change I.m I.k} {c' : Change J.m J.k}
    (old : B.changes[i]? = some c) (new : C.changes[i]? = some c')
    (w : StageWidth (B.stage i)) (regular : w.Regular (B.stage i))
    {d n M K' : ℕ} (v : Width d n M K')
    (head : c.instructions[0]? = some (.absorb w.formula))
    (head' : c'.instructions[0]? = some (.absorb v.formula)) :
    ∃ u : StageWidth (C.stage i), HEq u v ∧ u.Regular (C.stage i) := by
  obtain ⟨skip,bound,selected,receipts⟩ := chron.stageReceipts
  have length : K.path.length = E.path.length+skip := by
    have read := receipts.length_eq
    rw [List.length_drop] at read
    by_cases small : skip ≤ K.path.length
    · omega
    · have eq : skip = 1 := by omega
      have present := (List.getElem?_eq_some_iff.mp (selected eq)).1
      simp only [Endpoint.instructions,List.length_map] at present
      omega
  exact receipts.retested_boundary_width B C (by omega) pairs old new w regular v head head'

#print axioms Retention.StageReceipts.matched_boundary_width
#print axioms Retention.StageReceipts.retested_boundary_width
#print axioms Retention.chronological.retested_boundary_width

end Hilbert16.CleanRoom
