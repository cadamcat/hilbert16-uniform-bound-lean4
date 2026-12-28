import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundaryCapacity
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OrdinaryStore
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveInjection
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSegment
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ResidualOrigin
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.StructuralCompositionLayout
import Hilbert16.CleanRoom.UnchangedSteps
/-! # The initial added rows at the boundaries of a replay -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J E : Endpoint source}
  {B : Segment X X Y} {V : Segment X I J} {S : Segment Y J E}

private theorem coordinates_equal {N : ℕ} {U : Set (Space N)} (op : IsOpen U) {a : Space N} (inside : a ∈ U)
    {i j : Fin N} (read : ∀ x ∈ U, x i=x j) : i=j := by
  have eq : (fun x : Space N => x i) =ᶠ[𝓝 a] fun x => x j :=
    (show ∀ᶠ x in 𝓝 a, x ∈ U from op.mem_nhds inside).mono read
  have derivative : fderiv ℝ (fun x : Space N => x i) a = fderiv ℝ (fun x : Space N => x j) a :=
    eq.fderiv_eq
  rw [(hasFDerivAt_apply (𝕜 := ℝ) i a).fderiv,(hasFDerivAt_apply (𝕜 := ℝ) j a).fderiv] at derivative
  by_contra ne
  have test := DFunLike.congr_fun derivative (Pi.single i (1:ℝ))
  simp [ContinuousLinearMap.proj_apply,Pi.single_eq_of_ne,Ne.symm ne] at test

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual retained traces of the lower added inputs also
account for every added input of the original augmented start.
The equality of their counts uses the unchanged insertion. -/
theorem Segment.added_trace_inverse (B : Segment X X Y) (dim : Y.n=X.n) (ins : S.retention.sameInsertion V.retention)
    (trace : ∀ j ∉ range S.retention.position, ∃ l ∉ range V.retention.position,
      Change.preserves V.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j)) :
    ∀ l ∉ range V.retention.position, ∃ j ∉ range S.retention.position,
      Change.preserves V.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j) := by
  classical
  choose q outside path using fun j : {j // j ∉ range S.retention.position} => trace j.val j.property
  let f : {j // j ∉ range S.retention.position} → {l // l ∉ range V.retention.position} :=
    fun j => ⟨q j,outside j⟩
  have inj : Function.Injective f := by
    intro i j eq
    have read : q i=q j := congrArg Subtype.val eq
    apply Subtype.ext
    apply coordinates_equal J.field.core.realDomain_open (J.anchors.admissible 0)
    intro x hx
    rw [← V.read_retained (path i) x,← V.read_retained (path j) x,read]
  have count := Segment.sameInsertion_addedCount B V S dim ins
  have surj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, count.symm⟩ |>.2
  intro l hl
  obtain ⟨j,eq⟩ := surj ⟨l,hl⟩
  have value : q j=l := congrArg Subtype.val eq
  exact ⟨j.val,j.property,value ▸ path j⟩

/-- A retained ordinary coordinate of the initial chart is still
an independent ordinary coordinate at every prefix of its trace. -/
theorem Segment.boundary_read_of_trace (V : Segment X I J)
    (l : Fin I.n) (j : Fin (J.n+J.k))
    (trace : Change.preserves V.changes (InputPlace.ofIndex (Fin.castAdd I.k l)) (InputPlace.ofIndex j))
    (a : ℕ) : (V.atBoundary a).boundedOutput (Fin.castAdd I.k l) := by
  have split : V.changes = V.changes.take a ++ V.changes.drop a :=
    (List.take_append_drop _ _).symm
  have path := trace
  unfold Change.preserves at path
  rw [split,List.filterMap_append] at path
  obtain ⟨place,initial,tail⟩ := (follows_append _ _ _ _ _).mp path
  let Q := V.atBoundary a
  have valid := Follows.target_valid Q.shape_fits initial (InputPlace.valid_index (Fin.castAdd I.k l))
  have valid' : place.valid (V.stage a).n (V.stage a).k := by
    rw [← Q.sameFree]
    exact valid
  obtain ⟨slot,eq⟩ := valid'.index
  have initial' : Change.preserves Q.changes (InputPlace.ofIndex (Fin.castAdd I.k l)) (InputPlace.ofIndex slot) := by
    rw [← eq]
    exact initial
  have ordinary : ∃ q : Fin (V.stage a).n, slot = Fin.castAdd (V.stage a).k q := by
    induction h : slot using Fin.addCases with
    | left i => exact ⟨i,rfl⟩
    | right i =>
      have path := initial'
      rw [h,InputPlace.ofIndex_left,InputPlace.ofIndex_right] at path
      have impossible := path.free_iff.mpr (rfl : InputPlace.free i.val = .free i.val)
      cases impossible
  obtain ⟨q,rfl⟩ := ordinary
  exact Q.boundedOutput_coordinate _ q fun x _ => Q.read_retained initial' x

/-- Through a retained trace, a positive reading of a bounded lower
input is a positive reading of its actual initial added coordinate.
This applies to a whole prefix or to the terminal lower layout. -/
theorem Segment.boundedOutput_after_trace (V : Segment X I J) (Q : Segment J J E)
    (l : Fin I.n) (j : Fin J.n)
    (trace : Change.preserves V.changes (InputPlace.ofIndex (Fin.castAdd I.k l))
      (InputPlace.ofIndex (Fin.castAdd J.k j)))
    (read : Q.boundedOutput (Fin.castAdd J.k j)) :
    (V.extend Q).boundedOutput (Fin.castAdd I.k l) := by
  obtain ⟨f,adm,pos,val⟩ := read
  refine ⟨f,adm,pos,fun x hx => ?_⟩
  rw [Segment.extend_atStart,Function.comp_apply,V.read_retained trace,val x hx]

/-- Every ordinary coordinate of the lower initial chart has an
actual positive read at each of its completed boundaries, either
as an unchanged coordinate or through its stored slot. -/
theorem Segment.ordinary_read_of_stored_start (S : Segment Y J E)
    (stored : S.StoredStart) (a : ℕ) (ha : a ≤ S.changes.length) (i : Fin J.n) :
    (S.atBoundary a).boundedOutput (Fin.castAdd J.k i) := by
  let Q := S.atBoundary a
  rcases Nat.eq_zero_or_pos (S.structuralIndex a) with zero | pos
  · obtain ⟨h,dim,read⟩ := S.sameInputs_initial ha zero
    have dn : J.n=(S.stage a).n := by have free := Q.sameFree; omega
    let j := Fin.cast dn i
    apply Q.boundedOutput_coordinate _ j
    intro x _
    change J.inputAt (S.stage a) h x (Fin.castAdd J.k i) = _
    rw [read,show Fin.cast dim (Fin.castAdd J.k i) = Fin.castAdd (S.stage a).k j from Fin.ext rfl]
  · exact Q.boundedOutput_of_store i (stored.after pos i)

private theorem boundary_transport (C : Segment X I E) (j : ℕ)
    {D : Endpoint source} (Q : Segment X I D) (dim : D=C.stage j)
    (retain : Q.retention=C.retention) (clock : Q.clock=C.clock)
    (steps : Q.changes=C.changes.take j) (l : Fin (I.n+I.k))
    (read : Q.boundedOutput l) : (C.atBoundary j).boundedOutput l := by
  subst D
  rw [← C.atBoundary_unique j Q retain clock steps]
  exact read

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each bounded added row has a genuine reading at every
chronological boundary of the composed calculation. Before the
lower start this is its retained independent coordinate. After
the lower start it is the ordinary reading of the corresponding
lower input, through the actual trace. -/
theorem Segment.composed_boundary_reads (B : Segment X X Y)
    (V : Segment X I J) (S : Segment Y J E)
    (dim : Y.n=X.n) (ins : S.retention.sameInsertion V.retention)
    (trace : ∀ j ∉ range S.retention.position, ∃ l ∉ range V.retention.position,
      Change.preserves V.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j))
    (stored : S.StoredStart) :
    let C := V.extend S.suffix
    ∀ a ≤ C.changes.length, ∀ l : Fin I.n, Fin.castAdd I.k l ∉ range C.retention.position →
      (C.atBoundary a).boundedOutput (Fin.castAdd I.k l) := by
  intro C a ha l outside
  obtain ⟨j,_,path⟩ := Segment.added_trace_inverse B dim ins trace _ outside
  have ordinary : ∃ q : Fin J.n, j=Fin.castAdd J.k q := by
    induction eq : j using Fin.addCases with
    | left q => exact ⟨q,rfl⟩
    | right q =>
      have h := path
      rw [eq,InputPlace.ofIndex_left,InputPlace.ofIndex_right] at h
      have impossible := h.free_iff.mpr (rfl : InputPlace.free q.val = .free q.val)
      cases impossible
  obtain ⟨j,rfl⟩ := ordinary
  by_cases le : a ≤ V.changes.length
  · apply boundary_transport C a (V.atBoundary a) (V.extend_stage S.suffix le).symm rfl rfl ?_ _
      (V.boundary_read_of_trace l _ path a)
    change V.changes.take a = C.changes.take a
    rw [Segment.extend_changes,List.take_append_of_le_length le]
  · obtain ⟨q,rfl⟩ : ∃ q, a=V.changes.length+q := ⟨a-V.changes.length,by omega⟩
    have hq : q ≤ S.changes.length := by
      change V.changes.length+q ≤ (V.extend S.suffix).changes.length at ha
      rw [Segment.extend_changes,List.length_append,List.length_map] at ha
      exact Nat.le_of_add_le_add_left ha
    let Q := V.extend (S.atBoundary q).suffix
    have stage : (S.stage q) = C.stage (V.changes.length+q) :=
      (V.extend_stage_tail S.suffix q).symm
    have changes : Q.changes=C.changes.take (V.changes.length+q) := by
      rw [Segment.extend_changes,Segment.extend_changes,List.take_length_add_append,← List.map_take]
      rfl
    have read : (S.atBoundary q).suffix.boundedOutput (Fin.castAdd J.k j) :=
      S.ordinary_read_of_stored_start stored q hq j
    exact boundary_transport C _ Q stage rfl rfl changes _ (V.boundedOutput_after_trace _ l j path read)

#print axioms Segment.added_trace_inverse
#print axioms Segment.boundary_read_of_trace
#print axioms Segment.boundedOutput_after_trace
#print axioms Segment.ordinary_read_of_stored_start
#print axioms Segment.composed_boundary_reads

end Hilbert16.CleanRoom
