import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalCounts
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LayoutThroughStores
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveBoundary
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundedPlainVisibleComposition
import Hilbert16.CleanRoom.Tools.BoundedSquareComposition
import Hilbert16.CleanRoom.Tools.ComposedLayout
import Hilbert16.CleanRoom.Tools.ExactReplayCut
import Hilbert16.CleanRoom.Tools.ReplayCutLayout
import Hilbert16.CleanRoom.Tools.StoredRecordReads
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.UnchangedSteps
import Hilbert16.Retest.PrefixSupport
/-! # The response on the common product cut

A selection and a product cut keep the square, the record readings and the
inverse Jacobian of a completed calculation. The records are read from their
stores, so a store of every added input while it is unchanged suffices.
Source: `05-elimination.tex:84–98,383–400,413–435,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

section stores

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E Z U W : Endpoint source}

/-- The stores of a calculation remain stores of every extension. -/
theorem Segment.StoresRecords.extend {C : Segment X I E} (h : C.StoresRecords) (S : Segment E E Z) :
    (C.extend S).StoresRecords := by
  intro j fresh
  obtain ⟨t,d,l,z,changeAt,kept⟩ := h j fresh
  have lt : t < C.changes.length := (List.getElem?_eq_some_iff.mp changeAt).1
  refine ⟨t,d,l,z,?_,?_⟩
  · rw [Segment.extend_changes,List.getElem?_append_left lt]
    exact changeAt
  · rw [Segment.extend_changes,List.take_append_of_le_length lt.le]
    exact kept

namespace Layout

variable {B : Segment X I U} (L : Layout B e r) (V : Segment X I W) (same : U.SameInputs W)
  (retain : V.retention = B.retention)
  (reads : ∀ j : Fin I.n, Fin.castAdd I.k j ∉ range V.retention.position → V.boundedOutput (Fin.castAdd I.k j))
  (shape : V.shape = B.shape)

/-- `follow`, with the records read at the end instead of all initial stores. -/
def followAdded : Layout V e r where
  perm := L.perm.trans (finCongr same.choose_spec.choose)
  old j := by
    have dim := same.choose_spec.choose
    have hk := B.sameFree.symm.trans V.sameFree
    rw [Equiv.trans_apply, L.old]
    apply Fin.ext
    change U.n + (B.retention.free j).val = W.n + (V.retention.free j).val
    rw [retain]
    omega
  records := L.records
  exogenous := L.exogenous
  added j := by rw [retain]; exact L.added j
  disjoint := L.disjoint
  passive i := by
    rw [Equiv.trans_apply, finCongr_apply, InputPlace.ofIndex_cast (B.sameFree.symm.trans V.sameFree)]
    change Follows Shape.keeps V.shape _ _
    rw [shape]
    exact L.passive i
  free_records i j eq x _ := by rw [eq]; exact V.read_added_free x j
  bounded_records i j eq := by
    rw [eq]
    apply reads j
    have outside := (L.added (Fin.castAdd I.k j)).mp (.inl ⟨i,eq⟩)
    rwa [retain]

theorem followAdded_assemble (a t : ℕ) (clock : V.index a = B.index t) (z : Space (X.n + e)) :
    U.inputAt W same.choose ((L.followAdded V same retain reads shape).assemble a z) =
      L.assemble t z := by
  funext i
  obtain ⟨i, rfl⟩ := L.perm.surjective i
  rw [same.choose_spec.choose_spec]
  change (L.followAdded V same retain reads shape).assemble a z
    ((L.followAdded V same retain reads shape).perm i) = _
  rw [assemble, assemble, Equiv.symm_apply_apply, Equiv.symm_apply_apply, clock]

theorem followAdded_square (a t : ℕ) (clock : V.index a = B.index t) :
    (L.followAdded V same retain reads shape).square a = L.square t := by
  funext z
  unfold square physical Segment.input
  have start : V.atStart ((L.followAdded V same retain reads shape).assemble a z) = B.atStart (L.assemble t z) := by
    rw [B.atStart_through V same.choose, Function.comp_apply,
      L.followAdded_assemble V same retain reads shape a t clock]
  rw [start, retain]

end Layout

end stores

namespace Segment.ExactReplayCut

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Y I I₀ J E : Endpoint source}
  {B : Segment X I₀ Y} {V : Segment X I J} {S : Segment Y J E}
  (R : ExactReplayCut B V S)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected common product cut retains the old square, exact
record readings, and inverse Jacobian at the selected hits. Its
ordinary and free room contains a smaller terminal power ball. -/
theorem layout_room_added (L : Layout S 0 r) (ok : L.Regular) (stores : S.StoresRecords)
    (ρ : ℕ → ℝ) (pw loss : ℕ) (ε : ℝ) (hε : 0 < ε)
    (near : ∀ᶠ a in atTop, ∀ x ∈ E.field.core.realDomain,
      dist x (E.anchors.point (R.selector a)) < ε → x ∈ productSet R.ordinary R.free)
    (unit : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1)
    (room : RoomIn E.anchors.point ρ pw (frozenSlice S.oldFree E.anchors.point) E.field.core.realDomain)
    (jac : L.JacobianBound id L.anchor ρ loss) :
    ∃ (L' : Layout (S.extend R.tail) 0 r), L'.Regular ∧
      (S.extend R.tail).StoresRecords ∧
      (∀ a, L'.square a = L.square (R.selector a)) ∧
      L'.JacobianBound id L'.anchor (ρ ∘ R.selector) loss ∧
      RoomIn R.D.anchors.point (ρ ∘ R.selector) pw
        (frozenSlice (S.extend R.tail).oldFree R.D.anchors.point) R.D.field.core.realDomain := by
  let S' := S.extend R.tail
  have stores' : S'.StoresRecords := stores.extend R.tail
  have readsEnd : ∀ j : Fin J.n, Fin.castAdd J.k j ∉ range S'.retention.position →
      S'.boundedOutput (Fin.castAdd J.k j) :=
    fun j fresh => S'.boundedOutput_of_last _ (stores'.boundaryReads _ le_rfl j fresh)
  let same := R.tail_same_inputs
  let L' := L.followAdded S' same rfl readsEnd R.extended_shape
  have hits := ok.1.extend R.hits R.plain
  have square (a : ℕ) : L'.square a = L.square (R.selector a) :=
    L.followAdded_square S' same rfl readsEnd R.extended_shape _ _
      (congrFun R.extended_clock a)
  have anchor (a : ℕ) : L'.anchor a = L.anchor (R.selector a) := by
    -- All independent entries have their literal selected value.
    apply L.assemble_injective (R.selector a)
    have eq := L.followAdded_assemble S' same rfl readsEnd R.extended_shape a (R.selector a)
      (congrFun R.extended_clock a) (L'.anchor a)
    rw [← eq,L'.assemble_anchor hits,L.assemble_anchor ok.1]
    have read := (E.readingSegment_maps R.strict R.cut R.points).1
    change (E.readingSegment R.strict R.cut R.points).atStart (R.D.anchors.point a) = _
    exact congrFun read (R.D.anchors.point a)
  have jac' : L'.JacobianBound id L'.anchor (ρ ∘ R.selector) loss := by
    obtain ⟨K,hK,bound⟩ := jac
    refine ⟨K,hK,?_⟩
    filter_upwards [R.strict.tendsto_atTop.eventually bound] with a ha
    rw [id_eq,square,anchor]
    exact ha
  have noRest : R.tail.noRestriction := by
    intro l mem
    change Change.restrict l ∈ ([.select,.narrow R.ordinary R.free] : List (Change E.m E.k)) at mem
    simp at mem
  have noProm : R.tail.promotionCount=0 := by
    unfold Segment.promotionCount
    change (([.select,.narrow R.ordinary R.free] : List (Change E.m E.k)).filter _).length = 0
    rfl
  have valid := S.extend_valid R.tail ok.2.2.1 (fun j c read => by
    have h := List.mem_of_getElem? read
    change c ∈ [.select,.narrow R.ordinary R.free] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> trivial)
  have count : r=S'.promotionCount := by
    rw [S.extend_promotion_count,noProm,Nat.add_zero]
    exact ok.count
  have regular : L'.Regular := ⟨hits,S.extend_no_restriction R.tail ok.2.1 noRest,valid,
    count.trans (congrArg List.length (List.filter_congr (fun c _ => by cases c <;> rfl))),
    by obtain ⟨_,_,h⟩ := jac'; exact h.mono fun _ c => c.1⟩
  refine ⟨L',regular,stores',square,jac',?_⟩
  obtain ⟨c,hc,oldRoom⟩ := room
  let c' := min c ε
  have hc' : 0 < c' := lt_min hc hε
  refine ⟨c',hc',?_⟩
  filter_upwards [R.strict.tendsto_atTop.eventually oldRoom,R.strict.tendsto_atTop.eventually unit,near]
    with a ha hu hn x hx
  have oldFree : S'.oldFree = S.oldFree := by
    funext j
    exact Fin.ext rfl
  have point : R.D.anchors.point a = E.anchors.point (R.selector a) := rfl
  have dist' : dist x (E.anchors.point (R.selector a)) < c * ρ (R.selector a)^pw :=
    (mem_ball.mp hx.1).trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hu.1.le _))
  have inFree : x ∈ frozenSlice S.oldFree E.anchors.point (R.selector a) := by
    intro j
    have read := hx.2 j
    change x (Fin.natAdd R.D.n (S'.oldFree j)) =
      R.D.anchors.point a (Fin.natAdd R.D.n (S'.oldFree j)) at read
    rw [oldFree,point] at read
    exact read
  have admitted := ha ⟨mem_ball.mpr dist',inFree⟩
  have small : dist x (E.anchors.point (R.selector a)) < ε := by
    rw [← point]
    exact (mem_ball.mp hx.1).trans_le
      ((mul_le_of_le_one_right hc'.le (pow_le_one₀ hu.1.le hu.2)).trans (min_le_right _ _))
  exact hn x admitted small


end Segment.ExactReplayCut

#print axioms Segment.StoresRecords.extend
#print axioms Layout.followAdded_square
#print axioms Segment.ExactReplayCut.layout_room_added

end Hilbert16.CleanRoom
