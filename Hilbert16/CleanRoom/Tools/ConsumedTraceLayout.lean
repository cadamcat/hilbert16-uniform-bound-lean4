import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveChronology
import Hilbert16.CleanRoom.PromotionPositions
import Hilbert16.CleanRoom.ResidualPath
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # The recorded residuals traced to their consuming promotions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} {C : Segment X I E}

private theorem Promotion.directSlot_place {n K l M f : ℕ} (p : Promotion l M f)
    (ξ : Fin (n+K)) (dim : n = l+1) (free : K = f) (slot : HEq ξ p.directSlot) :
    InputPlace.ofIndex ξ = InputPlace.residual p.residual := by
  subst n K
  obtain rfl := eq_of_heq slot
  unfold Promotion.directSlot
  cases p.residual <;> simp [InputPlace.residual]

namespace Segment

/-- The trace of an independent input which is consumed at the
specified actual promotion. -/
def ConsumedTrace (C : Segment X I E) (j : ℕ) (u : Fin (I.n+I.k)) : Prop :=
  ∃ (l d : ℕ) (b : Space l) (p : Promotion l I.m I.k)
    (v : Option (PacketFormula d (l+1) I.m I.k)),
    C.changes[j]? = some (.promotion d b p v) ∧
      Change.preserves (C.changes.take j) (InputPlace.ofIndex u) (InputPlace.residual p.residual)

/-- A position consumed by an earlier promotion cannot travel through
that promotion to the direct residual of any later one. -/
theorem ConsumedTrace.distinct {a b : ℕ} {u v : Fin (I.n+I.k)}
    (first : C.ConsumedTrace a u) (second : C.ConsumedTrace b v) (ordered : a < b) : u ≠ v := by
  obtain ⟨l,d,c,p,w,read,trace⟩ := first
  obtain ⟨l',d',c',p',w',read',trace'⟩ := second
  have atFirst : (C.changes.take b)[a]? = some (.promotion d c p w) := by
    rw [List.getElem?_take_of_lt ordered]
    exact read
  have before : Change.preserves ((C.changes.take b).take a) (InputPlace.ofIndex u) (InputPlace.residual p.residual) := by
    rwa [List.take_take,Nat.min_eq_left ordered.le]
  intro eq
  exact (Change.preserves.ne_residual trace' atFirst before) (congrArg InputPlace.ofIndex eq.symm)

end Segment

namespace Layout

variable (L : Layout C e r)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every admitted promotion traces its input back to a recorded
coordinate. It cannot consume one of the exogenous coordinates,
which are retained through the whole segment. -/
theorem traced_record {j l d : ℕ} {b : Space l} {p : Promotion l I.m I.k}
    {v : Option (PacketFormula d (l+1) I.m I.k)}
    (read : C.changes[j]? = some (.promotion d b p v))
    (valid : C.validChange j (.promotion d b p v)) :
    ∃ (a : Fin r) (ξ : Fin ((C.stage j).n+(C.stage j).k)), HEq ξ p.directSlot ∧
      C.ConsumedTrace j (L.records a) ∧
      ∀ x : Space ((C.stage j).n+(C.stage j).k), I.inputAt (C.stage j) (C.earlier_stage j) x (L.records a) = x ξ := by
  obtain ⟨_,w,ξ,z,eq,slot,transverse,regular,additional,u,fresh,trace⟩ := valid
  have dim := (C.promotion_origin read).1
  have free := (C.earlier_stage j).oldFree.choose
  have place : InputPlace.ofIndex ξ = InputPlace.residual p.residual :=
    p.directSlot_place ξ dim free.symm slot
  have atPlace : Change.preserves (C.changes.take j) (InputPlace.ofIndex u) (InputPlace.residual p.residual) := by
    rwa [place] at trace
  have record : u ∈ range L.records := by
    rcases (L.added u).mpr fresh with h | h
    · exact h
    · obtain ⟨a,rfl⟩ := h
      exact False.elim ((Change.preserves.ne_residual (L.passive a) read atPlace) rfl)
  obtain ⟨a,rfl⟩ := record
  refine ⟨a,ξ,slot,⟨l,d,b,p,v,read,atPlace⟩,?_⟩
  intro x
  exact (C.atBoundary j).read_retained trace x

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A full list of distinct actual promotion positions, with one
position per record, determines a consumption assignment directly
from the admitted traces. This does not require globally comparing
input maps of independently chosen field lists. -/
theorem consumes_of_promotion_sites (indices : Fin r ↪ Fin C.changes.length)
    (promotion : ∀ i, ∃ (l d : ℕ) (b : Space l) (p : Promotion l I.m I.k)
      (v : Option (PacketFormula d (l+1) I.m I.k)), C.changes[(indices i).val]? = some (.promotion d b p v))
    (valid : ∀ j c, C.changes[j]? = some c → C.validChange j c) : L.consumes := by
  have trace (i : Fin r) : ∃ (a : Fin r) (ξ : Fin ((C.stage (indices i).val).n+(C.stage (indices i).val).k))
      (l d : ℕ) (b : Space l) (p : Promotion l I.m I.k) (v : Option (PacketFormula d (l+1) I.m I.k)),
        C.changes[(indices i).val]? = some (.promotion d b p v) ∧ HEq ξ p.directSlot ∧
        C.ConsumedTrace (indices i).val (L.records a) ∧
        ∀ x : Space ((C.stage (indices i).val).n+(C.stage (indices i).val).k),
          I.inputAt (C.stage (indices i).val) (C.earlier_stage _) x (L.records a) = x ξ := by
    obtain ⟨l,d,b,p,v,read⟩ := promotion i
    obtain ⟨a,ξ,slot,traced,values⟩ := L.traced_record read (valid _ _ read)
    exact ⟨a,ξ,l,d,b,p,v,read,slot,traced,values⟩
  choose q ξ l d c p v receipts using trace
  have inj : Function.Injective q := by
    intro a b eq
    by_contra distinct
    have different : (indices a).val ≠ (indices b).val := fun he => distinct (indices.injective (Fin.ext he))
    rcases lt_or_gt_of_ne different with h | h
    · exact (Segment.ConsumedTrace.distinct (receipts a).2.2.1 (receipts b).2.2.1 h) (congrArg L.records eq)
    · exact (Segment.ConsumedTrace.distinct (receipts b).2.2.1 (receipts a).2.2.1 h) (congrArg L.records eq.symm)
  let permutation := Equiv.ofBijective q ⟨inj,Finite.surjective_of_injective inj⟩
  let newIndices : Fin r ↪ Fin C.changes.length :=
    ⟨fun a => indices (permutation.symm a),indices.injective.comp permutation.symm.injective⟩
  refine ⟨newIndices,?_⟩
  intro a
  let i := permutation.symm a
  have eq : q i = a := permutation.apply_symm_apply a
  have receipt := receipts i
  refine ⟨l i,d i,c i,p i,v i,C.earlier_stage _,ξ i,receipt.1,receipt.2.1,?_⟩
  intro x _
  change I.inputAt (C.stage (indices i).val) (C.earlier_stage _) x (L.records a) = x (ξ i)
  exact (congrArg (fun j => I.inputAt (C.stage (indices i).val) (C.earlier_stage _) x (L.records j)) eq.symm).trans
    (receipt.2.2.2 x)

#print axioms Segment.ConsumedTrace.distinct
#print axioms Layout.traced_record
#print axioms Layout.consumes_of_promotion_sites

end Layout
end Hilbert16.CleanRoom
