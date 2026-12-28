import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessEntry
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionThicknessAdmission
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.WrittenSlot
import Hilbert16.Retest.PrefixSupport
/-! # Admission of the retested thickness boundaries

The width is checked at the actual first store in each matched block.
Source: `05-elimination.tex:233–245,256–262,792–816`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I J E D : Endpoint source} {B : Segment X I E} {V : Segment Y J D}

private theorem width_store_at_stage {j d l : ℕ} (b : Space l) (u : Space 1)
    (floor : ThicknessFloor d l I.m I.k)
    (changeAt : B.changes[j]? = some (.thickness b u floor))
    (valid : B.validChange j (.thickness b u floor)) :
    ∃ w : StageWidth (B.stage j), w.Regular (B.stage j) ∧
      E.instructions[B.boundary j]? = some (.absorb w.formula) := by
  have inside : B.boundary j < B.boundary (j+1) := by
    rw [B.boundary_succ changeAt]
    simp [Change.instructions,Replacement.thickness,Replacement.withFresh]
  have get := B.instruction_inside changeAt le_rfl inside
  have original : E.instructions[B.boundary j]? = some (.absorb floor.width.formula) := by
    simpa [Change.instructions,Replacement.thickness,Replacement.withFresh] using get
  obtain ⟨w,eq,regular⟩ := valid
  obtain ⟨_,_,_,typed,_⟩ := E.each_write _ _ original d rfl
  have replace := thickness_store_of_heq typed eq
  exact ⟨w,regular,original.trans (congrArg some replace)⟩

/-- The selected thickness is admitted on the actual retested stage,
using the bound and positive limit carried by the matched old store. -/
theorem valid_thickness_at_matched_boundary {p : Retention E D} {skip : ℕ}
    (receipts : p.StageReceipts skip) {j d l d' l' : ℕ}
    {b : Space l} {u : Space 1} {f : ThicknessFloor d l I.m I.k}
    {b' : Space l'} {u' : Space 1} {f' : ThicknessFloor d' l' J.m J.k}
    (old : B.changes[j]? = some (.thickness b u f))
    (new : V.changes[j]? = some (.thickness b' u' f'))
    (clock : V.boundary j = B.boundary j + skip)
    (valid : B.validChange j (.thickness b u f)) : V.validChange j (.thickness b' u' f') := by
  obtain ⟨w,reg,stored⟩ := width_store_at_stage b u f old valid
  have inside : B.boundary j < E.path.length := by
    have bound := (List.getElem?_eq_some_iff.mp stored).choose
    simpa only [Endpoint.instructions, List.length_map] using bound
  have next : V.boundary j < V.boundary (j+1) := by
    rw [V.boundary_succ new]
    simp [Change.instructions,Replacement.thickness,Replacement.withFresh]
  have get := V.instruction_inside new le_rfl next
  have raised : D.instructions[B.boundary j+skip]? = some (.absorb f'.width.formula) := by
    rw [← clock]
    simpa [Change.instructions,Replacement.thickness,Replacement.withFresh] using get
  obtain ⟨w',eq,reg'⟩ := receipts.regular_width_at_store inside w reg f'.width stored raised
  change ∃ v : StageWidth (D.atStep (V.boundary j)), HEq v f'.width ∧ v.Regular (D.atStep (V.boundary j))
  rw [clock]
  exact ⟨w',eq,reg'⟩

private theorem valid_at_matched_boundary {p : Retention E D} {skip e : ℕ}
    (receipts : p.StageReceipts skip) {j : ℕ} {c : Change I.m I.k} {c' : Change J.m J.k}
    (pair : LiftedChange source e c c') (allowed : c.StructuralOrThickness)
    (old : B.changes[j]? = some c) (new : V.changes[j]? = some c')
    (clock : V.boundary j = B.boundary j + skip) (valid : B.validChange j c) :
    V.validChange j c' := by
  cases c' <;> try exact V.validChange_of_structural j _ trivial
  case scaling => exact False.elim (show False from pair.2.1)
  case promotion => exact False.elim (show False from pair.2.1)
  case thickness =>
    have notStructural : ¬ c.Structural := fun h => pair.2.2.1.mp h
    cases c <;> try exact False.elim (notStructural trivial)
    case scaling => exact False.elim (show False from allowed)
    case promotion => exact False.elim (show False from allowed)
    case thickness => exact valid_thickness_at_matched_boundary receipts old new clock valid

/-- Every change of the regrouped replay is admitted at its matched
boundary. -/
theorem valid_of_lifted_thickness_changes {p : Retention E D} {skip e : ℕ}
    (receipts : p.StageReceipts skip) (first : J.path.length = I.path.length + skip)
    (matched : List.Forall₂ (LiftedChange source e) B.changes V.changes)
    (allowed : ∀ c ∈ B.changes, c.StructuralOrThickness)
    (valid : ∀ j c, B.changes[j]? = some c → B.validChange j c) :
    ∀ j c, V.changes[j]? = some c → V.validChange j c := by
  intro j c read
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp read
  have old : j < B.changes.length := matched.length_eq.symm ▸ h
  have pair := (List.forall₂_iff_get.mp matched).2 j old h
  have clock : V.boundary j = B.boundary j + skip := by
    unfold boundary
    simp only [Endpoint.instructions,List.length_map,first,LiftedChange.prefix_length matched j]
    omega
  exact valid_at_matched_boundary receipts pair (allowed _ (List.getElem_mem old))
    (List.getElem?_eq_getElem old) read clock (valid _ _ (List.getElem?_eq_getElem old))

#print axioms valid_thickness_at_matched_boundary
#print axioms valid_of_lifted_thickness_changes

end Hilbert16.CleanRoom.Segment
