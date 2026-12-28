import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActiveBoundaries
import Hilbert16.CleanRoom.BoundaryPlacement
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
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
import Hilbert16.CleanRoom.Tools.ExtendedSuffixIntervals
import Hilbert16.CleanRoom.Tools.RegularPrefixPositions
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.StructuralArity
/-! # The common boundary layouts of an inherited-floor thickness

The completed regular block has no consumed residuals. After that
block each boundary of the lifted profile keeps its ordered records
and exogenous inputs through the same actual passive traces. These
orders depend on the fixed completed block and the common lifted
profile, independently of record accuracy.
Source: `05-elimination.tex:84–98,334–381,403–435,649–673,943–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y J K E : Endpoint source}
  (C : Segment X J K) (S : Segment Y K E)

def compositeRecordOrder (D : PrefixData K) (dim : J.n=K.n) (i : ℕ) : List (Fin (J.n+J.k)) :=
  if i ≤ C.shape.length then [] else (D.recordOrder (i-C.shape.length)).map
    (Fin.cast (congrArg₂ Nat.add dim C.sameFree).symm)

def compositeExogenousOrder (D : PrefixData K) (dim : J.n=K.n) (i : ℕ) : List (Fin (J.n+J.k)) :=
  if i ≤ C.shape.length then List.ofFn C.retention.extra else (D.exogenousOrder (i-C.shape.length)).map
    (Fin.cast (congrArg₂ Nat.add dim C.sameFree).symm)

theorem composite_shape_length : (C.extend S.suffix).shape.length = C.shape.length+S.shape.length := by
  simp only [shape,extend_changes,List.filterMap_append,List.length_append]
  rw [Change.shape_length_cast]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Each actual positive structural boundary has a layout carrying
the prescribed composite record and exogenous order. -/
theorem composite_boundary_orders (dim : J.n=K.n) (ordinary : X.n=Y.n) (free : X.k=Y.k)
    (pass : S.retention.Passive) (ins : S.retention.sameInsertion C.retention)
    (structural : ∀ c ∈ C.changes, c.Structural)
    (keepOrd : ∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a))
    (keep : ∀ i ∉ range C.retention.position, ∀ sh ∈ C.shape, sh.keeps (InputPlace.ofIndex i) (InputPlace.ofIndex i))
    {D : PrefixData K} {ρ : ℕ → ℝ} (localHits : S.Hits) (profile : PrefixInvariant S D ρ order) :
    let G := C.extend S.suffix
    ∀ j, j < G.changes.length → 0 < G.structuralIndex j →
      ∃ (e' r' : ℕ) (Q : Layout (G.atBoundary j) e' r'),
        List.ofFn Q.records = C.compositeRecordOrder D dim (G.structuralIndex j) ∧
        List.ofFn Q.exogenous = C.compositeExogenousOrder D dim (G.structuralIndex j) := by
  let G := C.extend S.suffix
  dsimp only
  intro j hj positive
  let B := G.atBoundary j
  by_cases early : j ≤ C.changes.length
  · have steps : B.changes = C.changes.take j := by
      change G.changes.take j = _
      rw [C.extend_changes,List.take_append_of_le_length early]
    have stage : G.stage j = C.stage j := C.extend_stage S.suffix early
    have arity : J.n = (G.stage j).n := by rw [stage,C.boundary_ordinaryCount dim]
    have keepB : ∀ i ∉ range B.retention.position, ∀ sh ∈ B.shape,
        sh.keeps (InputPlace.ofIndex i) (InputPlace.ofIndex i) := by
      intro i hi sh mem
      apply keep _ hi
      rw [Segment.shape,steps] at mem
      obtain ⟨c,hc,eq⟩ := List.mem_filterMap.mp mem
      exact List.mem_filterMap.mpr ⟨c,List.mem_of_mem_take hc,eq⟩
    have count : G.structuralIndex j ≤ C.shape.length := by
      change B.shape.length ≤ C.shape.length
      rw [Segment.shape,steps]
      exact List.Sublist.length_le ((List.take_sublist j C.changes).filterMap Change.shape)
    refine ⟨B.retention.addedCount,0,Layout.all_exogenous_of_kept B arity keepB,?_,?_⟩
    · change [] = C.compositeRecordOrder D dim (G.structuralIndex j)
      simp [compositeRecordOrder,count]
    · change List.ofFn C.retention.extra = C.compositeExogenousOrder D dim (G.structuralIndex j)
      simp [compositeExogenousOrder,count]
  obtain ⟨q,rfl⟩ : ∃ q, j = C.changes.length+q := ⟨j-C.changes.length,by omega⟩
  have qlt : q < S.changes.length := by
    rw [C.extend_changes,List.length_append,List.length_map] at hj
    exact Nat.lt_of_add_lt_add_left hj
  have index : G.structuralIndex (C.changes.length+q) = C.shape.length+S.structuralIndex q :=
    C.structuralIndex_extend_tail S.suffix q
  have stage : G.stage (C.changes.length+q) = S.stage q := C.extend_stage_tail S.suffix q
  have steps : (C.extend (S.atBoundary q).suffix).changes = G.changes.take (C.changes.length+q) := by
    change C.changes ++ ((S.changes.take q).map (Change.cast C.sameFlag.symm C.sameFree.symm)) =
      (C.changes ++ S.changes.map (Change.cast C.sameFlag.symm C.sameFree.symm)).take (C.changes.length+q)
    rw [List.take_length_add_append,List.map_take]
  by_cases zero : S.structuralIndex q = 0
  · have noShapes : (S.atBoundary q).shape = [] := List.length_eq_zero_iff.mp zero
    have fit := Change.fits_list (S.atBoundary q).changes (S.atBoundary q).retained_changes.2.1
    rw [show (S.atBoundary q).changes.filterMap Change.shape = [] from noShapes] at fit
    have arity : J.n = (G.stage (C.changes.length+q)).n := by
      rw [stage,dim]
      exact fit
    have empty : ((S.changes.take q).map (Change.cast C.sameFlag.symm C.sameFree.symm)).filterMap Change.shape = [] := by
      apply List.length_eq_zero_iff.mp
      rw [Change.shape_length_cast]
      exact zero
    have keepB : ∀ i ∉ range B.retention.position, ∀ sh ∈ B.shape,
        sh.keeps (InputPlace.ofIndex i) (InputPlace.ofIndex i) := by
      intro i hi sh mem
      apply keep _ hi
      change sh ∈ (G.changes.take (C.changes.length+q)).filterMap Change.shape at mem
      change sh ∈ ((C.changes ++ S.changes.map (Change.cast C.sameFlag.symm C.sameFree.symm)).take (C.changes.length+q)).filterMap Change.shape at mem
      rw [List.take_length_add_append,← List.map_take,List.filterMap_append,empty,List.append_nil] at mem
      exact mem
    have count : G.structuralIndex (C.changes.length+q) ≤ C.shape.length := by rw [index,zero,add_zero]
    refine ⟨B.retention.addedCount,0,Layout.all_exogenous_of_kept B arity keepB,?_,?_⟩
    · change [] = C.compositeRecordOrder D dim (G.structuralIndex _)
      simp [compositeRecordOrder,count]
    · change List.ofFn C.retention.extra = C.compositeExogenousOrder D dim (G.structuralIndex _)
      simp [compositeExogenousOrder,count]
  have after : ¬ G.structuralIndex (C.changes.length+q) ≤ C.shape.length := by rw [index]; omega
  have fixed := Eventually.of_forall (f := atTop) localHits.fixed_inputs
  obtain ⟨e',r',Q,recs,exos,_⟩ := (S.completed_iff_layout q fixed).mp (profile.2.2.2.1 q qlt.le).1
  obtain ⟨N,_,rec,exo,_⟩ := Q.of_retested_regular_prefix ordinary free dim pass ins structural keepOrd
  have transfer (Z : Endpoint source) (eq : G.stage (C.changes.length+q) = Z)
      (A : Segment X J Z) (M : Layout A e' r') (ret : A.retention=G.retention)
      (time : A.clock=G.clock) (letters : A.changes=G.changes.take (C.changes.length+q)) :
      ∃ N : Layout B e' r', N.records=M.records ∧ N.exogenous=M.exogenous := by
    subst Z
    obtain rfl := G.atBoundary_unique (C.changes.length+q) A ret time letters
    exact ⟨M,rfl,rfl⟩
  obtain ⟨N',nr,ne⟩ := transfer _ stage _ N rfl rfl steps
  have recEq (i : Fin r') : N.records i = Fin.cast (congrArg₂ Nat.add dim C.sameFree).symm (Q.records i) := by
    rw [← rec i,Fin.cast_cast,Fin.cast_eq_self]
  have extraEq (i : Fin e') : N.exogenous i = Fin.cast (congrArg₂ Nat.add dim C.sameFree).symm (Q.exogenous i) := by
    rw [← exo i,Fin.cast_cast,Fin.cast_eq_self]
  refine ⟨e',r',N',?_,?_⟩
  · rw [nr,compositeRecordOrder,if_neg after,index,Nat.add_sub_cancel_left,← recs,List.map_ofFn]
    exact congrArg List.ofFn (funext recEq)
  · rw [ne,compositeExogenousOrder,if_neg after,index,Nat.add_sub_cancel_left,← exos,List.map_ofFn]
    exact congrArg List.ofFn (funext extraEq)

end Hilbert16.CleanRoom.Segment

#print axioms Hilbert16.CleanRoom.Segment.composite_boundary_orders
