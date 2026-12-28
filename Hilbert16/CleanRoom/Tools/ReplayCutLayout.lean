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
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundedPlainVisibleComposition
import Hilbert16.CleanRoom.Tools.BoundedSquareComposition
import Hilbert16.CleanRoom.Tools.ExactReplayCut
import Hilbert16.CleanRoom.Tools.ExactReplayCutNear
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
import Hilbert16.CleanRoom.UnchangedSteps
import Hilbert16.Retest.PrefixSupport
/-! # The completed lower square after its common product cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment.ExactReplayCut
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Y I I₀ J E : Endpoint source}
  {B : Segment X I₀ Y} {V : Segment X I J} {S : Segment Y J E}
  (R : ExactReplayCut B V S)

theorem tail_same_inputs : E.SameInputs R.D := by
  refine ⟨R.tail.earlier,rfl,fun x j => ?_⟩
  have eq := (E.readingSegment_maps R.strict R.cut R.points).1
  change (E.readingSegment R.strict R.cut R.points).atStart x j = x j
  exact congrFun (congrFun eq x) j

theorem tail_index : R.tail.index = R.selector := E.readingSegment_index R.strict R.cut R.points

theorem extended_shape : (S.extend R.tail).shape=S.shape := by
  unfold Segment.shape
  rw [Segment.extend_changes,List.filterMap_append]
  change S.changes.filterMap Change.shape ++
    (([.select,.narrow R.ordinary R.free] : List (Change E.m E.k)).map
      (Change.cast S.sameFlag.symm S.sameFree.symm)).filterMap Change.shape = _
  have none : (([.select,.narrow R.ordinary R.free] : List (Change E.m E.k)).map
      (Change.cast S.sameFlag.symm S.sameFree.symm)).filterMap Change.shape = [] := by
    have generic {M K M' K' n : ℕ} (hm : M=M') (hk : K=K')
        (U : Set (Space n)) (W : Set (Space K)) :
        (([.select,.narrow U W] : List (Change M K)).map
          (Change.cast hm hk)).filterMap Change.shape = [] := by
      cases hm
      cases hk
      rfl
    exact generic _ _ _ _
  rw [none,List.append_nil]

theorem extended_clock : (S.extend R.tail).index = S.index ∘ R.selector := by
  rw [Segment.extend_index,← R.plain.index,R.tail_index]

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected common product cut retains the old square, exact
record readings, and inverse Jacobian at the selected hits. Its
ordinary and free room contains a smaller terminal power ball. -/
theorem layout_room (L : Layout S 0 r) (ok : L.Regular) (stored : S.StoredStart)
    (ρ : ℕ → ℝ) (pw loss : ℕ) (ε : ℝ) (hε : 0 < ε)
    (near : ∀ᶠ a in atTop, ∀ x ∈ E.field.core.realDomain,
      dist x (E.anchors.point (R.selector a)) < ε → x ∈ productSet R.ordinary R.free)
    (unit : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1)
    (room : RoomIn E.anchors.point ρ pw (frozenSlice S.oldFree E.anchors.point) E.field.core.realDomain)
    (jac : L.JacobianBound id L.anchor ρ loss) :
    ∃ (L' : Layout (S.extend R.tail) 0 r), L'.Regular ∧
      (S.extend R.tail).StoredStart ∧
      (∀ a, L'.square a = L.square (R.selector a)) ∧
      L'.JacobianBound id L'.anchor (ρ ∘ R.selector) loss ∧
      RoomIn R.D.anchors.point (ρ ∘ R.selector) pw
        (frozenSlice (S.extend R.tail).oldFree R.D.anchors.point) R.D.field.core.realDomain := by
  let S' := S.extend R.tail
  let stored' := stored.extend R.tail
  let same := R.tail_same_inputs
  let L' := L.follow S' same rfl stored'.last R.extended_shape
  have hits := ok.1.extend R.hits R.plain
  have square (a : ℕ) : L'.square a = L.square (R.selector a) :=
    L.follow_square S' same rfl stored'.last R.extended_shape _ _
      (congrFun R.extended_clock a)
  have anchor (a : ℕ) : L'.anchor a = L.anchor (R.selector a) := by
    -- All independent entries have their literal selected value.
    apply L.assemble_injective (R.selector a)
    have eq := L.follow_assemble S' same rfl stored'.last R.extended_shape a (R.selector a)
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
  refine ⟨L',regular,stored',square,jac',?_⟩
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

#print axioms tail_same_inputs
#print axioms extended_shape
#print axioms layout_room

end Hilbert16.CleanRoom.Segment.ExactReplayCut
