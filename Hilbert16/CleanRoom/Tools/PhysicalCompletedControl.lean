import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.PhysicalIndependentControl
import Hilbert16.CleanRoom.Tools.PhysicalPrefixForward
import Hilbert16.CleanRoom.Tools.PhysicalPrefixLayout
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # The completed boundary layouts on a paired physical replay -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X X' I I' E E' : Endpoint source} {B : Segment X I E} {C : Segment X' I' E'}
  {ρ ρ' : ℕ → ℝ} {t : ℕ → ℕ} {order : ℕ} {D : PrefixData I} {D' : PrefixData I'}

set_option backward.isDefEq.respectTransparency false in
private theorem paired_prefix_free {U U' : Endpoint source}
    {u : ℕ → ℕ} (physical : X.SelectedFields X' u)
    {x : ℕ → Space (I.n+I.k)} {s : ℕ → ℕ} (initial : I.FieldsAt I' x s)
    {y : ℕ → Space (U.n+U.k)} {v : ℕ → ℕ} (station : U.FieldsAt U' y v)
    (K : Segment X I U) (K' : Segment X' I' U')
    (free : HEq K'.retention.free K.retention.free) : HEq K'.oldFree K.oldFree := by
  obtain ⟨BX,HX,rfl,_,_,_⟩ := physical
  obtain ⟨BI,HI,rfl,_,_,_⟩ := initial
  obtain ⟨BU,HU,rfl,_,_,_⟩ := station
  unfold oldFree
  rw [eq_of_heq free]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem paired_hit_map {U U' : Endpoint source}
    (sel : E.SelectedFields E' t)
    {y : ℕ → Space (U.n+U.k)} {v : ℕ → ℕ}
    (station : U.FieldsAt U' y v) (h : U.Earlier E) (h' : U'.Earlier E')
    (map : HEq (U'.inputAt E' h') (U.inputAt E h)) : HEq (C.hitAt U' h') (B.hitAt U h ∘ t) := by
  obtain ⟨BE,HE,rfl,_,readE,_⟩ := sel
  obtain ⟨BU,HU,rfl,_,_,_⟩ := station
  apply heq_of_eq
  funext a
  unfold hitAt
  rw [eq_of_heq map]
  change U.inputAt E h (BE.point a) = _
  rw [readE]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7000000 in
/-- The actual corresponding boundary has the old coordinate layout
and the same square, record map and source domain at the transported
completed hits. This transfers every forward derivative estimate
without an exact physical hit at the intermediate stage anchors. -/
theorem Completed.on_paired_fields {j : ℕ} (test : B.Completed j ρ order D)
    (calculus : Packages.FormulaPacketClosure source)
    {u : ℕ → ℕ} (physical : X.SelectedFields X' u)
    {x : ℕ → Space (I.n+I.k)} {s : ℕ → ℕ} (initial : I.FieldsAt I' x s)
    (sel : E.SelectedFields E' t) (ht : StrictMono t)
    {y : ℕ → Space ((B.stage j).n+(B.stage j).k)} {v : ℕ → ℕ}
    (station : (B.stage j).FieldsAt (C.stage j) y v)
    (changed : HEq C.changes B.changes) (position : HEq C.retention.position B.retention.position)
    (free : HEq C.retention.free B.retention.free)
    (p : I.Earlier (B.stage j)) (p' : I'.Earlier (C.stage j))
    (prefixMap : HEq (I'.inputAt _ p') (I.inputAt _ p))
    (h : (B.stage j).Earlier E) (h' : (C.stage j).Earlier E')
    (suffixMap : HEq ((C.stage j).inputAt E' h') ((B.stage j).inputAt E h))
    (powers : D'.powers = D.powers) (records : HEq D'.recordOrder D.recordOrder)
    (exogenous : HEq D'.exogenousOrder D.exogenousOrder)
    (clock : u ∘ C.index = B.index ∘ t)
    (width : C.hitScale ρ' = B.hitScale ρ ∘ t) : C.Completed j ρ' order D' := by
  obtain ⟨Q,tail,retain,tick,steps,through,e,r,L,assemble,recs,exos,forward⟩ := test
  obtain rfl : Q = B.atBoundary j := B.atBoundary_unique j Q retain tick steps
  let Q' := C.atBoundary j
  have prefixEq : HEq Q'.atStart (B.atBoundary j).atStart := prefixMap
  have prefixChanges : HEq Q'.changes (B.atBoundary j).changes := by
    obtain ⟨BI,HI,rfl,_,_,_⟩ := initial
    change HEq (C.changes.take j) (B.changes.take j)
    rw [eq_of_heq changed]
  have prefixPosition : HEq Q'.retention.position (B.atBoundary j).retention.position := position
  have prefixFree : HEq Q'.oldFree (B.atBoundary j).oldFree :=
    paired_prefix_free physical initial station (B.atBoundary j) Q' free
  obtain ⟨L',perm,rec,exo⟩ := L.paired_fields_copy calculus physical initial station prefixEq prefixChanges prefixPosition prefixFree
  have points := paired_hit_map (B := B) (C := C) sel station h h' suffixMap
  let oldTime := (B.stage j).indexAt E h
  let newTime := (C.stage j).indexAt E' h'
  have idx(a : ℕ) : u (Q'.index (newTime a)) = (B.atBoundary j).index (oldTime (t a)) := by
    change u ((C.atBoundary j).index ((C.stage j).indexAt E' h' a)) = _
    rw [C.atBoundary_index,B.atBoundary_index]
    exact congrFun clock a
  obtain ⟨assembled,forward'⟩ := L.forward_on_paired_fields L' physical initial station prefixEq position perm rec
    t ht oldTime newTime (B.hitAt (B.stage j) h) (C.hitAt (C.stage j) h') points idx width assemble forward
  have structureIndex : C.structuralIndex j = B.structuralIndex j := by
    obtain ⟨BI,HI,rfl,_,_,_⟩ := initial
    unfold structuralIndex
    simp only [eq_of_heq changed]
  have referenceOrders : List.ofFn L'.records = D'.recordOrder (C.structuralIndex j) ∧
      List.ofFn L'.exogenous = D'.exogenousOrder (C.structuralIndex j) := by
    obtain ⟨BI,HI,rfl,_,_,_⟩ := initial
    rw [structureIndex,eq_of_heq rec,eq_of_heq records,eq_of_heq exo,eq_of_heq exogenous]
    exact ⟨recs,exos⟩
  refine ⟨Q',h',rfl,rfl,rfl,?_,e,r,L',assembled,referenceOrders.1,referenceOrders.2,?_⟩
  · intro a
    exact ⟨h'.inside _ (E'.anchors.admissible a),C.atBoundary_input j _⟩
  · rw [structureIndex,powers]
    exact forward'

#print axioms Completed.on_paired_fields

end Hilbert16.CleanRoom.Segment
