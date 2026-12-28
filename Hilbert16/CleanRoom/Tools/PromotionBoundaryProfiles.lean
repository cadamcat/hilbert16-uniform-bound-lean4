import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActiveBoundaries
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.BoundaryPlacement
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InsertionIndex
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AllExogenousProfile
import Hilbert16.CleanRoom.Tools.PromotionFinalProfile
import Hilbert16.CleanRoom.Tools.PromotionGlobalLayout
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.StructuralArity
import Hilbert16.Retest.PrefixSupport
/-! # The layouts at every structural boundary of the promoted calculation

Before a promotion all added coordinates are independent. Afterwards,
its actual local prefix profile chooses the order of the records and
remaining exogenous variables. The physical prefix reads those
positions through the same retained added-coordinate trace.
Source: `05-elimination.tex:84–98,334–381,403–435,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k r order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X U I₀ I E : Endpoint source}

namespace Change

private theorem shapeCount_cast {M K M' K' : ℕ} (hm : M = M') (hk : K = K') (cs : List (Change M K)) :
    ((cs.map (Change.cast hm hk)).filterMap Change.shape).length = (cs.filterMap Change.shape).length := by
  subst M' K'
  have idCast : Change.cast (rfl : M = M) (rfl : K = K) = id := funext fun _ => rfl
  rw [idCast,List.map_id]

end Change

namespace Segment

variable (G : Segment X I₀ I) (V : Segment U I E)

theorem structuralIndex_append_tail (j : ℕ) :
    (G.extend V.suffix).structuralIndex (G.changes.length+j) = G.shape.length + V.structuralIndex j := by
  simp only [structuralIndex,extend_changes,List.take_length_add_append,← List.map_take,List.filterMap_append,List.length_append,shape]
  rw [Change.shapeCount_cast]
  rfl

theorem shape_append_length : (G.extend V.suffix).shape.length = G.shape.length + V.shape.length := by
  simp only [shape,extend_changes,List.filterMap_append,List.length_append]
  rw [Change.shapeCount_cast]
  rfl

private theorem embedding_val_of_heq {a a' c c' : ℕ} (ha : a = a') (hc : c = c')
    {f : Fin a ↪o Fin c} {g : Fin a' ↪o Fin c'} (h : HEq f g) (i : Fin a) :
    (f i).val = (g (Fin.cast ha i)).val := by
  subst a' c'
  obtain rfl := eq_of_heq h
  rfl

/-- The two original free blocks occupy the same final positions at
every boundary of the suffix. -/
theorem prepend_oldFree (free : X.k = U.k) (insertion : V.retention.sameInsertion G.retention)
    (j : Fin X.k) : (G.extend V.suffix).oldFree j = V.oldFree (Fin.cast free j) := by
  apply Fin.ext
  exact embedding_val_of_heq free G.sameFree insertion.2.1 j

/-- The actual passive ordinary block and old free positions are
retained in every structural shape of the physical prefix. -/
theorem physical_keeps_added (active : G.retention.Passive) (structural : ∀ c ∈ G.changes, c.Structural)
    (keep : ∀ j < I₀.n-X.n, ∀ sh ∈ G.shape, sh.keeps (.ordinary j) (.ordinary j)) :
    ∀ i ∉ range G.retention.position, ∀ sh ∈ G.shape, sh.keeps (InputPlace.ofIndex i) (InputPlace.ofIndex i) := by
  intro i fresh sh mem
  induction i using Fin.addCases with
  | left i =>
    rw [InputPlace.ofIndex_left]
    exact keep _ ((active.ordinary_not_range i).mp ((Retention.position_ordinary_not_range i).mp fresh)) sh mem
  | right i =>
    rw [InputPlace.ofIndex_right]
    obtain ⟨c,hc,eq⟩ := List.mem_filterMap.mp mem
    have hs := structural c hc
    cases c <;> simp [Change.shape,Change.Structural] at eq hs
    all_goals subst sh
    · exact Or.inl ⟨i.val,rfl,rfl⟩
    all_goals exact ⟨trivial,rfl⟩

/-- Transport a layout placed at an actual boundary to the segment
read from the complete history at that boundary. -/
theorem boundary_layout_transport {C : Segment X I₀ E} {Z : Endpoint source} {e r : ℕ} (j : ℕ)
    (stageEq : C.stage j = Z) (D : Segment X I₀ Z) (L : Layout D e r)
    (retained : D.retention = C.retention) (time : D.clock = C.clock)
    (steps : D.changes = C.changes.take j) :
    ∃ M : Layout (C.atBoundary j) e r, M.records = L.records ∧ M.exogenous = L.exogenous := by
  subst Z
  obtain rfl := C.atBoundary_unique j D retained time steps
  exact ⟨L,rfl,rfl⟩

end Segment

namespace Layout

variable {G : Segment X I₀ I} {V : Segment U I E} (M : Layout V 0 r)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- The global boundary orders agree with the actual layouts before
and after the consumed residual. The completed member's order is
read from its local prefix invariant, while the independent variables
of the physical prefix remain in the initial order. -/
theorem prependPhysical_boundary_orders (trace : G.AddedTrace V.retention)
    (dim : X.n = U.n) (free : X.k = U.k) (ordinary : I₀.n = I.n)
    (ins : V.retention.sameInsertion G.retention)
    (keep : ∀ i ∉ range G.retention.position, ∀ sh ∈ G.shape, sh.keeps (InputPlace.ofIndex i) (InputPlace.ofIndex i))
    (active : 0 < V.shape.length)
    (localHits : V.Hits) {D : PrefixData I} {ρ : ℕ → ℝ}
    (invariant : PrefixInvariant V D ρ order)
    (records : List.ofFn M.records = D.recordOrder D.shape.length)
    (extra : List.ofFn M.exogenous = D.exogenousOrder D.shape.length) :
    let C := G.extend V.suffix
    let L := M.prependPhysical trace dim free (G.prepend_oldFree V free ins)
    ∃ (recordOrder exogenousOrder : ℕ → List (Fin (I₀.n+I₀.k))),
      (recordOrder 0 = [] ∧ exogenousOrder 0 = List.ofFn C.retention.extra) ∧
      (recordOrder C.shape.length = List.ofFn L.records ∧ exogenousOrder C.shape.length = List.ofFn L.exogenous) ∧
      ∀ j, j < C.changes.length → 0 < C.structuralIndex j →
        ∃ (e' r' : ℕ) (Q : Layout (C.atBoundary j) e' r'),
          List.ofFn Q.records = recordOrder (C.structuralIndex j) ∧ List.ofFn Q.exogenous = exogenousOrder (C.structuralIndex j) := by
  classical
  let C := G.extend V.suffix
  let L := M.prependPhysical trace dim free (G.prepend_oldFree V free ins)
  let castDim : I.n+I.k = I₀.n+I₀.k := congrArg₂ (·+·) ordinary.symm G.sameFree.symm
  let read (j : Fin (I.n+I.k)) : Fin (I₀.n+I₀.k) :=
    if h : j ∉ range V.retention.position then (trace.origin ⟨j,h⟩).val else Fin.cast castDim j
  have readAdded (j : Fin (I.n+I.k)) (fresh : j ∉ range V.retention.position) :
      read j = (trace.origin ⟨j,fresh⟩).val := by
    dsimp [read]
    rw [dif_pos fresh]
  let recordOrder (i : ℕ) := if i ≤ G.shape.length then [] else (D.recordOrder (i-G.shape.length)).map read
  let exogenousOrder (i : ℕ) := if i ≤ G.shape.length then List.ofFn C.retention.extra else (D.exogenousOrder (i-G.shape.length)).map read
  have terminal : C.shape.length = G.shape.length + V.shape.length := G.shape_append_length V
  have dShape : D.shape = V.shape := invariant.1.1.symm
  have readRecords : List.ofFn L.records = (List.ofFn M.records).map read := by
    rw [List.map_ofFn]
    congr 1
    funext j
    change (M.prependPhysicalLayout trace dim free _).records j = _
    rw [prependPhysicalLayout_records]
    change (trace.origin ⟨M.records j,_⟩).val = read (M.records j)
    exact (readAdded _ ((M.added _).mp (.inl (Set.mem_range_self j)))).symm
  have readExtra : List.ofFn L.exogenous = (List.ofFn M.exogenous).map read := by
    rw [List.map_ofFn]
    congr 1
    funext j
    exact Fin.elim0 j
  have last : ¬ C.shape.length ≤ G.shape.length := by rw [terminal]; omega
  refine ⟨recordOrder,exogenousOrder,⟨by simp [recordOrder],?_⟩,?_,?_⟩
  · change exogenousOrder 0 = List.ofFn C.retention.extra
    simp [exogenousOrder]
  · change (recordOrder C.shape.length = List.ofFn L.records) ∧ (exogenousOrder C.shape.length = List.ofFn L.exogenous)
    dsimp only [recordOrder,exogenousOrder]
    rw [if_neg last,if_neg last,terminal,Nat.add_sub_cancel_left,← dShape,← records,← extra]
    exact ⟨readRecords.symm,readExtra.symm⟩
  intro j hj positive
  let B := C.atBoundary j
  by_cases early : j ≤ G.changes.length
  · have steps : B.changes = G.changes.take j := by
      change (C.changes.take j) = _
      rw [Segment.extend_changes,List.take_append_of_le_length early]
    have stage : C.stage j = G.stage j := G.extend_stage V.suffix early
    have arity : I₀.n = (C.stage j).n := by rw [stage,G.boundary_ordinaryCount ordinary]
    have keepB : ∀ i ∉ range B.retention.position, ∀ sh ∈ B.shape,
        sh.keeps (InputPlace.ofIndex i) (InputPlace.ofIndex i) := by
      intro i hi sh mem
      apply keep _ hi
      rw [Segment.shape,steps] at mem
      obtain ⟨c,hc,eq⟩ := List.mem_filterMap.mp mem
      exact List.mem_filterMap.mpr ⟨c,List.mem_of_mem_take hc,eq⟩
    have count : C.structuralIndex j ≤ G.shape.length := by
      change B.shape.length ≤ G.shape.length
      rw [Segment.shape,steps]
      exact List.Sublist.length_le ((List.take_sublist j G.changes).filterMap Change.shape)
    refine ⟨B.retention.addedCount,0,all_exogenous_of_kept B arity keepB,?_,?_⟩
    · change [] = recordOrder (C.structuralIndex _)
      dsimp only [recordOrder]
      rw [if_pos count]
    · change List.ofFn C.retention.extra = exogenousOrder (C.structuralIndex _)
      dsimp only [exogenousOrder]
      rw [if_pos count]
  obtain ⟨q,rfl⟩ : ∃ q, j = G.changes.length+q := ⟨j-G.changes.length,by omega⟩
  have qlt : q < V.changes.length := by
    rw [G.extend_changes,List.length_append,List.length_map] at hj
    exact Nat.lt_of_add_lt_add_left hj
  have index := G.structuralIndex_append_tail V q
  have stage : C.stage (G.changes.length+q) = V.stage q := G.extend_stage_tail V.suffix q
  have steps : (G.extend (V.atBoundary q).suffix).changes = C.changes.take (G.changes.length+q) := by
    change G.changes ++ ((V.changes.take q).map (Change.cast G.sameFlag.symm G.sameFree.symm)) =
      (G.changes ++ V.changes.map (Change.cast G.sameFlag.symm G.sameFree.symm)).take (G.changes.length+q)
    rw [List.take_length_add_append, List.map_take]
  by_cases zero : V.structuralIndex q = 0
  · have noShapes : (V.atBoundary q).shape = [] := List.length_eq_zero_iff.mp zero
    have fit := Change.fits_list (V.atBoundary q).changes (V.atBoundary q).retained_changes.2.1
    rw [show (V.atBoundary q).changes.filterMap Change.shape = [] from noShapes] at fit
    have arity : I₀.n = (C.stage (G.changes.length+q)).n := by
      rw [stage,ordinary]
      exact fit
    have noLiftShapes : (((V.changes.take q).map (Change.cast G.sameFlag.symm G.sameFree.symm)).filterMap Change.shape) = [] := by
      apply List.length_eq_zero_iff.mp
      rw [Change.shapeCount_cast]
      exact zero
    have keepB : ∀ i ∉ range B.retention.position, ∀ sh ∈ B.shape,
        sh.keeps (InputPlace.ofIndex i) (InputPlace.ofIndex i) := by
      intro i hi sh mem
      apply keep _ hi
      change sh ∈ (C.changes.take (G.changes.length+q)).filterMap Change.shape at mem
      change sh ∈ ((G.changes ++ V.changes.map (Change.cast G.sameFlag.symm G.sameFree.symm)).take (G.changes.length+q)).filterMap Change.shape at mem
      rw [List.take_length_add_append,← List.map_take,List.filterMap_append,noLiftShapes,List.append_nil] at mem
      exact mem
    have count : C.structuralIndex (G.changes.length+q) ≤ G.shape.length := by rw [index,zero,add_zero]
    refine ⟨B.retention.addedCount,0,all_exogenous_of_kept B arity keepB,?_,?_⟩
    · change [] = recordOrder (C.structuralIndex _)
      dsimp only [recordOrder]
      rw [if_pos count]
    · change List.ofFn C.retention.extra = exogenousOrder (C.structuralIndex _)
      dsimp only [exogenousOrder]
      rw [if_pos count]
  have after : ¬ C.structuralIndex (G.changes.length+q) ≤ G.shape.length := by rw [index]; omega
  have fixed := Eventually.of_forall (f := atTop) localHits.fixed_inputs
  obtain ⟨e',r',Q,recs,exos,_⟩ := (V.completed_iff_layout q fixed).mp (invariant.2.2.2.1 q qlt.le).1
  let S := V.atBoundary q
  have old := G.prepend_oldFree S free ins
  let N := Q.prependPhysicalLayout trace dim free old
  obtain ⟨Q',hr,he⟩ := Segment.boundary_layout_transport (G.changes.length+q) stage (G.extend S.suffix) N rfl rfl steps
  refine ⟨e',r',Q',?_,?_⟩
  · change List.ofFn Q'.records = recordOrder (C.structuralIndex (G.changes.length+q))
    dsimp only [recordOrder]
    rw [hr,if_neg after,index,Nat.add_sub_cancel_left,← recs]
    rw [List.map_ofFn]
    congr 1
    funext j
    change (Q.prependPhysicalLayout trace dim free old).records j = _
    rw [prependPhysicalLayout_records]
    change (trace.origin ⟨Q.records j,_⟩).val = read (Q.records j)
    exact (readAdded _ ((Q.added _).mp (.inl (Set.mem_range_self j)))).symm
  · change List.ofFn Q'.exogenous = exogenousOrder (C.structuralIndex (G.changes.length+q))
    dsimp only [exogenousOrder]
    rw [he,if_neg after,index,Nat.add_sub_cancel_left,← exos]
    rw [List.map_ofFn]
    congr 1
    funext j
    change (Q.prependPhysicalLayout trace dim free old).exogenous j = _
    rw [prependPhysicalLayout_exogenous]
    change (trace.origin ⟨Q.exogenous j,_⟩).val = read (Q.exogenous j)
    exact (readAdded _ ((Q.added _).mp (.inr (Set.mem_range_self j)))).symm

#print axioms Segment.structuralIndex_append_tail
#print axioms Segment.shape_append_length
#print axioms Segment.prepend_oldFree
#print axioms Segment.physical_keeps_added
#print axioms prependPhysical_boundary_orders

end Layout
end Hilbert16.CleanRoom
