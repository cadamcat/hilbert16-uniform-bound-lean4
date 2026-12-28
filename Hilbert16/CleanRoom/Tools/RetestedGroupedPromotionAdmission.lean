import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundaryInputs
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedReferenceValidChange
import Hilbert16.CleanRoom.Tools.FreeInsertionChanges
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestedBoundaryWidth
import Hilbert16.CleanRoom.Tools.RetestedBoundedRows
import Hilbert16.CleanRoom.Tools.RetestedFreeOrigins
import Hilbert16.CleanRoom.Tools.RetestedPromotionCorrection
import Hilbert16.CleanRoom.Tools.RetestedRecordBoundaries
import Hilbert16.CleanRoom.Tools.RetestedResidualGrouping
import Hilbert16.CleanRoom.Tools.RetestedThicknessAtBoundary
import Hilbert16.Retest.PrefixSupport
/-! # Admission of the grouped promotion on a retained stage

The promoted input has the trace of the corresponding free or
ordinary coordinate. The stored width is read from the actual
first instruction at the matched promotion boundary.
Source: `05-elimination.tex:84–118,254–269,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E J K : Endpoint source} {p : Retention E K}

theorem Promotion.slots_of_dimensions {l M K N K' : ℕ} (p : Promotion l M K)
    (hn : l+1 = N) (hk : K = K') :
    ∃ ξ z : Fin (N + K'), HEq ξ p.directSlot ∧ HEq z (Fin.castAdd K (Fin.last l)) ∧
      InputPlace.ofIndex (n := N) (k := K') ξ = InputPlace.residual p.residual := by
  subst N K'
  refine ⟨p.directSlot,Fin.castAdd K (Fin.last l),HEq.rfl,HEq.rfl,?_⟩
  cases h : p.residual <;> simp [Promotion.directSlot,h,InputPlace.residual]

set_option backward.isDefEq.respectTransparency false in
/-- The actual residual trace of the retested change is determined
by the original list and its retained bounded or free position. -/
theorem Segment.retested_promotion_origin
    (B : Segment X I E) (C : Segment X J K)
    (q : Retention I J) (start : C.retention = B.retention.compose q)
    (positions : ∀ i, (q.ordinary i).val = i.val)
    (pairs : List.Forall₂ (FreeRetestedChange source) B.changes C.changes)
    (residuals : List.Forall₂ (RetestedResidual q.free) B.changes C.changes)
    (valid : ∀ i c, B.changes[i]? = some c → B.validChange i c)
    {i d l d' l' : ℕ} {a : Space l} {a' : Space l'}
    {v : Promotion l I.m I.k} {v' : Promotion l' J.m J.k}
    {c : Option (PacketFormula d (l+1) I.m I.k)} {c' : Option (PacketFormula d' (l'+1) J.m J.k)}
    (old : B.changes[i]? = some (.promotion d a v c))
    (new : C.changes[i]? = some (.promotion d' a' v' c')) :
    ∃ j ∉ range C.retention.position,
      Change.preserves (C.changes.take i) (InputPlace.ofIndex j) (InputPlace.residual v'.residual) := by
  obtain ⟨ho,ro⟩ := List.getElem?_eq_some_iff.mp old
  obtain ⟨hn,rn⟩ := List.getElem?_eq_some_iff.mp new
  have left : B.changes.get ⟨i,ho⟩ = .promotion d a v c := ro
  have right : C.changes.get ⟨i,hn⟩ = .promotion d' a' v' c' := rn
  have metadata := (List.forall₂_iff_get.mp residuals).2 i ho hn
  rw [left,right] at metadata
  have sourceOrigin := B.positions_of_valid valid old
  cases hv : v.residual <;> cases hv' : v'.residual <;>
    simp only [RetestedResidual,hv,hv'] at metadata <;> try exact metadata.elim
  · simp only [hv,hv',InputPlace.residual] at sourceOrigin
    simp only [hv',InputPlace.residual]
    rw [← metadata]
    exact B.retested_bounded_origin_of_groups C q start positions pairs residuals i _ sourceOrigin
  · simp only [hv,hv',InputPlace.residual] at sourceOrigin
    simp only [hv',InputPlace.residual]
    rw [← metadata]
    exact B.retested_free_origin C q start residuals i _ sourceOrigin

set_option backward.isDefEq.respectTransparency false in
/-- The actual new promotion uses the paired independent input. Its
regular width and origin follow from the previous calculation. -/
theorem Retention.StageReceipts.retested_promotion_admission {skip : ℕ} (receipt : p.StageReceipts skip)
    (B : Segment X I E) (C : Segment X J K) (offset : J.path.length = I.path.length + skip)
    (q : Retention I J) (start : C.retention = B.retention.compose q)
    (positions : ∀ i, (q.ordinary i).val = i.val)
    (pairs : List.Forall₂ (FreeRetestedChange source) B.changes C.changes)
    (residuals : List.Forall₂ (RetestedResidual q.free) B.changes C.changes)
    (valid : ∀ i c, B.changes[i]? = some c → B.validChange i c)
    {i d l d' l' : ℕ} {a : Space l} {a' : Space l'}
    {v : Promotion l I.m I.k} {v' : Promotion l' J.m J.k}
    {c : Option (PacketFormula d (l+1) I.m I.k)} {c' : Option (PacketFormula d' (l'+1) J.m J.k)}
    (old : B.changes[i]? = some (.promotion d a v c))
    (new : C.changes[i]? = some (.promotion d' a' v' c'))
    (correction : Correction (C.stage i) c') (reference : C.ReferenceAdmission i (.promotion d' a' v' c')) :
    C.validChange i (.promotion d' a' v' c') := by
  have targetOrigin := B.retested_promotion_origin C q start positions pairs residuals valid old new
  let width := v.width.corrected c
  let width' := v'.width.corrected c'
  obtain ⟨_,w,ξ,z,same,_,_,reg,_,_⟩ := valid i _ old
  have head : (Change.promotion d a v c).instructions[0]? = some (.absorb w.formula) :=
    B.head_at_own_width old width rfl w same
  obtain ⟨w',same',reg'⟩ := receipt.retested_boundary_width B C offset pairs old new w reg width' head rfl
  obtain ⟨_,hn',_,hk'⟩ := C.width_store_dimensions new width' rfl
  obtain ⟨ξ',z',hx,hz,place⟩ := v'.slots_of_dimensions hn' hk'
  obtain ⟨j,fresh,trace⟩ := targetOrigin
  refine ⟨correction,w',ξ',z',same',hx,hz,reg',reference w' ξ' z' same' hx hz reg',j,fresh,?_⟩
  rw [place]
  exact trace

#print axioms Promotion.slots_of_dimensions
#print axioms Segment.retested_promotion_origin
#print axioms Retention.StageReceipts.retested_promotion_admission

set_option backward.isDefEq.respectTransparency false in
/-- At a selected change of the actual grouped calculation,
the matched width and residual trace pay the admission once its
initial promotion test has been supplied. -/
theorem Retention.StageReceipts.retested_grouped_admission_on {skip : ℕ} (receipt : p.StageReceipts skip)
    (B : Segment X I E) (C : Segment X J K) (offset : J.path.length = I.path.length + skip)
    (q : Retention I J) (start : C.retention = B.retention.compose q)
    (positions : ∀ i, (q.ordinary i).val = i.val)
    (pairs : List.Forall₂ (FreeRetestedChange source) B.changes C.changes)
    (residuals : List.Forall₂ (RetestedResidual q.free) B.changes C.changes)
    (valid : ∀ i c, B.changes[i]? = some c → B.validChange i c)
    (calculus : Packages.FormulaPacketClosure source) (test : ℕ → Prop)
    (firstReference : ∀ i d l (a : Space l) (v : Promotion l J.m J.k)
      (c : Option (PacketFormula d (l+1) J.m J.k)), C.changes[i]? = some (.promotion d a v c) →
        test i → B.structuralIndex i = 0 → C.ReferenceAdmission i (.promotion d a v c)) :
    ∀ i c, test i → C.changes[i]? = some c → C.validChange i c := by
  intro i c' checked new
  have hn := (List.getElem?_eq_some_iff.mp new).1
  have ho : i < B.changes.length := pairs.length_eq.symm ▸ hn
  obtain ⟨c,old⟩ : ∃ c, B.changes[i]? = some c := ⟨_,List.getElem?_eq_getElem ho⟩
  have pair : FreeRetestedChange source c c' := by
    have left : B.changes.get ⟨i,ho⟩ = c := (List.getElem?_eq_some_iff.mp old).2
    have right : C.changes.get ⟨i,hn⟩ = c' := (List.getElem?_eq_some_iff.mp new).2
    have read := (List.forall₂_iff_get.mp pairs).2 i ho hn
    rwa [left,right] at read
  cases c' <;> try exact receipt.retested_nonpromotion_admission B C offset pairs old new (valid i _ old) trivial
  case scaling => exact False.elim pair.target_not_scaling
  case promotion d a v vCorr =>
    have reference : C.ReferenceAdmission i (.promotion d a v vCorr) := by
      intro w ξ z eqWidth eqξ eqz reg first
      have atStart := (B.retested_record_boundary C pairs i).2.trans first
      exact firstReference i d _ a v vCorr new checked atStart w ξ z eqWidth eqξ eqz reg first
    cases c <;> try exact False.elim (Bool.noConfusion (show false = true from pair.2.2.1))
    case promotion =>
      obtain ⟨oldCorrection,w,_,_,width,_,_,_,_,_⟩ := valid i _ old
      obtain ⟨correction,_⟩ := receipt.retested_promotion_correction B C offset pairs calculus
        old new w width oldCorrection
      exact receipt.retested_promotion_admission B C offset q start positions pairs residuals valid old new
        correction reference

set_option backward.isDefEq.respectTransparency false in
/-- The selected grouped recipe is admitted at every change. -/
theorem Retention.StageReceipts.retested_grouped_admission {skip : ℕ} (receipt : p.StageReceipts skip)
    (B : Segment X I E) (C : Segment X J K) (offset : J.path.length = I.path.length + skip)
    (q : Retention I J) (start : C.retention = B.retention.compose q)
    (positions : ∀ i, (q.ordinary i).val = i.val)
    (pairs : List.Forall₂ (FreeRetestedChange source) B.changes C.changes)
    (residuals : List.Forall₂ (RetestedResidual q.free) B.changes C.changes)
    (valid : ∀ i c, B.changes[i]? = some c → B.validChange i c)
    (calculus : Packages.FormulaPacketClosure source)
    (firstReference : ∀ i d l (a : Space l) (v : Promotion l J.m J.k)
      (c : Option (PacketFormula d (l+1) J.m J.k)), C.changes[i]? = some (.promotion d a v c) →
        B.structuralIndex i = 0 → C.ReferenceAdmission i (.promotion d a v c)) :
    ∀ i c, C.changes[i]? = some c → C.validChange i c := by
  intro i c read
  exact receipt.retested_grouped_admission_on B C offset q start positions pairs residuals valid calculus
    (fun _ => True) (fun i d l a v c read _ first => firstReference i d l a v c read first)
    i c trivial read

set_option backward.isDefEq.respectTransparency false in
/-- After the initial structural change, the retested correction,
width and residual trace give admission on the actual matched stage. -/
theorem Retention.StageReceipts.retested_grouped_later_admission {skip : ℕ} (receipt : p.StageReceipts skip)
    (B : Segment X I E) (C : Segment X J K) (offset : J.path.length = I.path.length + skip)
    (q : Retention I J) (start : C.retention = B.retention.compose q)
    (positions : ∀ i, (q.ordinary i).val = i.val)
    (pairs : List.Forall₂ (FreeRetestedChange source) B.changes C.changes)
    (residuals : List.Forall₂ (RetestedResidual q.free) B.changes C.changes)
    (valid : ∀ i c, B.changes[i]? = some c → B.validChange i c)
    (calculus : Packages.FormulaPacketClosure source)
    :
    ∀ i c, B.structuralIndex i ≠ 0 → C.changes[i]? = some c → C.validChange i c := by
  exact receipt.retested_grouped_admission_on B C offset q start positions pairs residuals valid calculus
    (fun i => B.structuralIndex i ≠ 0) (fun _ _ _ _ _ _ _ later first => (later first).elim)

#print axioms Retention.StageReceipts.retested_grouped_admission_on
#print axioms Retention.StageReceipts.retested_grouped_admission
#print axioms Retention.StageReceipts.retested_grouped_later_admission

end Hilbert16.CleanRoom
