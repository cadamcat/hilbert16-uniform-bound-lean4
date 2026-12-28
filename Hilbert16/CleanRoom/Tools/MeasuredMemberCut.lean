import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.NonstructuralStep
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundedOutputCut
import Hilbert16.CleanRoom.Tools.LayoutAlongCut
import Hilbert16.CleanRoom.Tools.LiteralSlots
import Hilbert16.CleanRoom.Tools.MemberAlongCut
import Hilbert16.CleanRoom.Tools.QuietPreludeCompose
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
import Hilbert16.CleanRoom.Tools.TerminalSelectionKeepsActive
/-! # A measured member followed by a selected product cut of its final chart

A selected product cut of the final chart keeps the inputs and adds only quiet
changes. The layout of a measured member is carried to the cut member with its
bounded records read after the cut. The carried layout is regular. The member
keeps the active part at its counted start, consumes the same promotions,
keeps its records and exogenous inputs, its output bound and its exogenous
anchors, and its record error on the selected clock. With the chronological
control of the carried layout it is a measured member again.
Source: `05-elimination.tex:35–58,84–98,383–400,636–673,943–950`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The layout of a calculation carried to a selected product cut of its final
chart, with the bounded records read after the cut. -/
def Layout.readingCut (calculus : Packages.FormulaPacketClosure source) {X I E : Endpoint source}
    {C : Segment X I E} {e r : ℕ} (L : Layout C e r) {t : ℕ → ℕ} (ht : StrictMono t)
    {U : Set (Space E.n)} {W : Set (Space E.k)} (cut : Stage.cuttable E.slots U W)
    (points : ∀ a, E.anchors.point (t a) ∈ productSet U W) :
    Layout (C.extend (E.readingSegment ht cut points)) e r :=
  L.alongCut (C.extend (E.readingSegment ht cut points)) (Segment.readingCut_sameInputs ht cut points) rfl
    (C.readingCut_shape ht cut points)
    (fun i j eq => C.boundedOutput_readingCut calculus ht cut points (L.bounded_records i j eq))

private theorem drop_shapes_extend_quiet {X J E Z : Endpoint source} {C : Segment X J E}
    (S : Segment E E Z) (quiet : S.shape = []) {j : ℕ} (bound : j ≤ C.changes.length) :
    ((C.extend S).changes.drop j).filterMap Change.shape =
      (C.changes.drop j).filterMap Change.shape := by
  rw [C.extend_changes,List.drop_append_of_le_length bound,List.filterMap_append,
    Change.filterMap_cast_empty C.sameFlag.symm C.sameFree.symm quiet,List.append_nil]

set_option backward.isDefEq.respectTransparency false in
/-- Quiet changes at the end keep the active part at any counted start. -/
theorem KeepsActive.extend_quiet_at {X I V J E Z : Endpoint source} {B : Segment X I V}
    {C : Segment X J E} {p : Retention I J} {s : ℕ → ℕ} {w : StageWidth J}
    {plan : List (PendingStep I.m I.k)} {start : ℕ} (S : Segment E E Z) (quiet : S.shape = [])
    (keep : KeepsActive B plan p s w C start) : KeepsActive B plan p s w (C.extend S) start := by
  obtain ⟨clock,node,free,ordinary,slots,realized⟩ := keep
  refine ⟨clock,node,free,ordinary,slots,?_⟩
  apply Reached.elim realized
  intro K witness
  obtain ⟨before,after,g,sub,starts,gn,gf,names,stage,finish,prelude,permitted,floor⟩ := witness
  have early := prelude.1.trans prelude.2.1
  have prelude' := prelude.extend S
  have permitted' := (drop_shapes_extend_quiet S quiet prelude.2.1).symm ▸ permitted
  have stage' := stage.trans (C.extend_stage S early).symm
  exact K.reached _ ⟨before,after.trans S.earlier,g,sub,starts,gn,gf,names,stage',finish,prelude',
    permitted', floor.extend_quiet_from S quiet prelude.2.1⟩

set_option backward.isDefEq.respectTransparency false in
/-- Each record of the carried layout reads the same promotion at its unchanged
earlier stage. -/
theorem Layout.consumes.readingCut (calculus : Packages.FormulaPacketClosure source)
    {X I E : Endpoint source} {C : Segment X I E} {e r : ℕ} {L : Layout C e r} (h : L.consumes)
    {t : ℕ → ℕ} (ht : StrictMono t) {U : Set (Space E.n)} {W : Set (Space E.k)}
    (cut : Stage.cuttable E.slots U W) (points : ∀ a, E.anchors.point (t a) ∈ productSet U W) :
    (L.readingCut calculus ht cut points).consumes := by
  let S := E.readingSegment ht cut points
  let G := C.extend S
  obtain ⟨indices,consumed⟩ := h
  have length : C.changes.length ≤ G.changes.length := by
    rw [Segment.extend_changes,List.length_append]
    omega
  let retained : Fin r ↪ Fin G.changes.length :=
    ⟨fun i => Fin.castLE length (indices i),fun _ _ h =>
      indices.injective (Fin.ext (congrArg (fun j : Fin G.changes.length => j.val) h))⟩
  refine ⟨retained,fun i => ?_⟩
  let j := (indices i).val
  have bound : j < C.changes.length := (indices i).isLt
  obtain ⟨l,d,c,p,v,early,ξ,changeAt,slot,read⟩ := consumed i
  have changeAt' : G.changes[j]? = some (.promotion d c p v) := by
    rw [Segment.extend_changes,List.getElem?_append_left bound]
    exact changeAt
  have here (U : Endpoint source) (eq : U = C.stage j) :
      ∃ (early : I.Earlier U) (ξ : Fin (U.n+U.k)), HEq ξ p.directSlot ∧
        ∀ x ∈ U.field.core.realDomain, I.inputAt U early x (L.records i) = x ξ := by
    subst U
    exact ⟨early,ξ,slot,read⟩
  obtain ⟨early',ξ',slot',read'⟩ := here (G.stage j) (C.extend_stage S bound.le)
  exact ⟨l,d,c,p,v,early',ξ',changeAt',slot',read'⟩

variable {X I V J E : Endpoint source} {e r : ℕ}

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A measured member followed by a selected product cut of its final chart is a
measured member with the carried layout, once that layout is controlled. -/
theorem MeasuredMember.readingCut_of_controlled (calculus : Packages.FormulaPacketClosure source)
    {i : Fin (X.d+1)} {B : Segment X I V} {plan : List (PendingStep I.m I.k)}
    {refs : Fin r ↪ Fin (I.n+I.k)} {p : Retention I J} {s : ℕ → ℕ} {w : StageWidth J}
    {M order accuracy : ℕ} {D : PrefixData J} {C : Segment X J E} {L : Layout C e r} {st : ℕ}
    (h : MeasuredMember i B plan refs p s w M order accuracy D C L st)
    {t : ℕ → ℕ} (ht : StrictMono t) {U : Set (Space E.n)} {W : Set (Space E.k)}
    (cut : Stage.cuttable E.slots U W) (points : ∀ a, E.anchors.point (t a) ∈ productSet U W)
    (control : (L.readingCut calculus ht cut points).Controlled D (w.current J ∘ J.anchors.point) order
      (some accuracy)) :
    MeasuredMember i B plan refs p s w M order accuracy D (C.extend (E.readingSegment ht cut points))
      (L.readingCut calculus ht cut points) st := by
  let S := E.readingSegment ht cut points
  let Z := (E.selectedCut ht cut points).endpoint
  let G := C.extend S
  let L' := L.readingCut calculus ht cut points
  obtain ⟨ok,kept,consume,recorded,exogenous,field,_,fixed,v,time,error⟩ := h
  have regular : L'.Regular :=
    (L.alongCut_regular ok ht cut points
      (fun i j eq => C.boundedOutput_readingCut calculus ht cut points (L.bounded_records i j eq))).1
  have input : G.atStart = C.atStart := by
    rw [Segment.extend_atStart,show S.atStart = id from (E.readingSegment_maps ht cut points).1,
      Function.comp_id]
  have refIndex : J.indexAt Z G.earlier = J.indexAt E C.earlier ∘ t := by
    change J.indexAt Z (C.earlier.trans S.earlier) = _
    rw [Endpoint.indexAt_trans C.earlier S.earlier,(E.readingSegment_maps ht cut points).2]
  have sub : Z.field.core.realDomain ⊆ E.field.core.realDomain := (cut.choose 0).2.2.2
  refine ⟨regular,kept.extend_quiet_at S rfl,consume.readingCut calculus ht cut points,recorded,exogenous,
    ?_,control,?_,v ∘ t,?_,?_⟩
  · intro x inside
    have slot : G.outputSlot i regular.1.slots = C.outputSlot i ok.1.slots := by
      apply Fin.ext
      rw [Segment.extend_outputSlot_of_plain C S (E.readingSegment_plain ht cut points) i ok.1.slots
        S.earlier.d_le regular.1.slots]
      exact (E.readingSegment_plain ht cut points).outputSlot_val _ _
    change 0 < w.current J (G.atStart x) ∧
      |(Z.slots (G.outputSlot i regular.1.slots)).value x| ≤ (w.current J (G.atStart x)) ^ M
    rw [input,slot]
    exact field x (sub inside)
  · filter_upwards [ht.tendsto_atTop.eventually fixed] with a eq
    intro j
    change G.atStart (Z.anchors.point a) (L.exogenous j) =
      J.anchors.point (J.indexAt Z G.earlier a) (L.exogenous j)
    rw [input,refIndex]
    exact eq j
  · exact ht.tendsto_atTop.eventually time
  · obtain ⟨K,hK,ev⟩ := error
    refine ⟨K,hK,?_⟩
    filter_upwards [ht.tendsto_atTop.eventually ev] with a ha
    change ‖(fun j => G.atStart (Z.anchors.point a) (L.records j)) -
        (fun j => I.inputAt V B.earlier (V.anchors.point (v (t a))) (refs j))‖ ≤
      K * (w.current J ∘ J.anchors.point) (J.indexAt Z G.earlier a) ^ accuracy
    rw [input,refIndex]
    exact ha

#print axioms Layout.consumes.readingCut
#print axioms KeepsActive.extend_quiet_at
#print axioms MeasuredMember.readingCut_of_controlled

end Hilbert16.CleanRoom
