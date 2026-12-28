import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalCounts
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundedPlainVisibleComposition
import Hilbert16.CleanRoom.Tools.LayoutAlongCut
import Hilbert16.CleanRoom.Tools.ReplayCutLayout
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
import Hilbert16.CleanRoom.UnchangedSteps
import Hilbert16.Retest.PrefixSupport
/-! # A regular calculation after a selected product cut of its final chart

A selected product cut of the final chart keeps the inputs and adds no
structural change, no section and no promotion. A regular layout of the
calculation is carried to the cut calculation with the same coordinate order,
records and exogenous inputs, once the bounded records are read at the cut chart;
its square, anchor and record outputs are the old ones at the selected times,
and it stays regular. Source: `05-elimination.tex:35–58,84–98,383–400,627–635`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Segment

variable {X I E : Endpoint source} (S : Segment X I E) {t : ℕ → ℕ} (ht : StrictMono t)
  {U : Set (Space E.n)} {W : Set (Space E.k)} (cut : Stage.cuttable E.slots U W)
  (points : ∀ a, E.anchors.point (t a) ∈ productSet U W)

theorem readingCut_shape : (S.extend (E.readingSegment ht cut points)).shape = S.shape := by
  unfold Segment.shape
  rw [Segment.extend_changes,List.filterMap_append]
  change S.changes.filterMap Change.shape ++
    (([.select,.narrow U W] : List (Change E.m E.k)).map
      (Change.cast S.sameFlag.symm S.sameFree.symm)).filterMap Change.shape = _
  have none : (([.select,.narrow U W] : List (Change E.m E.k)).map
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

theorem readingCut_index : (S.extend (E.readingSegment ht cut points)).index = S.index ∘ t := by
  rw [Segment.extend_index,← (E.readingSegment_plain ht cut points).index,E.readingSegment_index ht cut points]

theorem readingCut_sameInputs : E.SameInputs (E.selectedCut ht cut points).endpoint := by
  refine ⟨(E.readingSegment ht cut points).earlier,rfl,fun x j => ?_⟩
  have eq := (E.readingSegment_maps ht cut points).1
  change (E.readingSegment ht cut points).atStart x j = x j
  exact congrFun (congrFun eq x) j

end Segment

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A regular layout carried to a selected product cut of the final chart is
regular, with its square, anchor and record outputs at the selected times. The
carried layout has the same coordinate order, records and exogenous inputs. -/
theorem Layout.alongCut_regular {X I E : Endpoint source} {S : Segment X I E} {e r : ℕ}
    (L : Layout S e r) (ok : L.Regular) {t : ℕ → ℕ} (ht : StrictMono t)
    {U : Set (Space E.n)} {W : Set (Space E.k)} (cut : Stage.cuttable E.slots U W)
    (points : ∀ a, E.anchors.point (t a) ∈ productSet U W)
    (bounded : ∀ i j, L.records i = Fin.castAdd I.k j →
      (S.extend (E.readingSegment ht cut points)).boundedOutput (L.records i)) :
    (L.alongCut (S.extend (E.readingSegment ht cut points)) (Segment.readingCut_sameInputs ht cut points) rfl
        (S.readingCut_shape ht cut points) bounded).Regular ∧
      (∀ a, (L.alongCut (S.extend (E.readingSegment ht cut points)) (Segment.readingCut_sameInputs ht cut points) rfl
        (S.readingCut_shape ht cut points) bounded).square a = L.square (t a)) ∧
      (∀ a, (L.alongCut (S.extend (E.readingSegment ht cut points)) (Segment.readingCut_sameInputs ht cut points) rfl
        (S.readingCut_shape ht cut points) bounded).anchor a = L.anchor (t a)) ∧
      ∀ a, (L.alongCut (S.extend (E.readingSegment ht cut points)) (Segment.readingCut_sameInputs ht cut points) rfl
        (S.readingCut_shape ht cut points) bounded).output a = L.output (t a) := by
  let T := E.readingSegment ht cut points
  let S' := S.extend T
  let same := Segment.readingCut_sameInputs ht cut points
  let L' := L.alongCut S' same rfl (S.readingCut_shape ht cut points) bounded
  have clock (a : ℕ) : S'.index a = S.index (t a) := congrFun (S.readingCut_index ht cut points) a
  have hits := ok.1.extend (E.readingSegment_hits ht cut points) (E.readingSegment_plain ht cut points)
  have square (a : ℕ) : L'.square a = L.square (t a) :=
    L.alongCut_square S' same rfl (S.readingCut_shape ht cut points) bounded a (t a) (clock a)
  have anchor (a : ℕ) : L'.anchor a = L.anchor (t a) := by
    funext i
    rfl
  have output (a : ℕ) : L'.output a = L.output (t a) :=
    L.alongCut_output S' same rfl (S.readingCut_shape ht cut points) bounded a (t a) (clock a)
  have noRest : T.noRestriction := by
    intro l mem
    change Change.restrict l ∈ ([.select,.narrow U W] : List (Change E.m E.k)) at mem
    simp at mem
  have noProm : T.promotionCount = 0 := by
    unfold Segment.promotionCount
    change (([.select,.narrow U W] : List (Change E.m E.k)).filter _).length = 0
    rfl
  have valid := S.extend_valid T ok.2.2.1 (fun j c read => by
    have h := List.mem_of_getElem? read
    change c ∈ [.select,.narrow U W] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> trivial)
  have count : r = S'.promotionCount := by
    rw [S.extend_promotion_count,noProm,Nat.add_zero]
    exact ok.count
  have jacobian : ∀ᶠ a in atTop, (fderiv ℝ (L'.square a) (L'.anchor a)).IsInvertible := by
    filter_upwards [ht.tendsto_atTop.eventually ok.2.2.2.2] with a ha
    rw [square,anchor]
    exact ha
  exact ⟨⟨hits,S.extend_no_restriction T ok.2.1 noRest,valid,
    count.trans (congrArg List.length (List.filter_congr (fun c _ => by cases c <;> rfl))),jacobian⟩,
    square,anchor,output⟩

#print axioms Segment.readingCut_shape
#print axioms Segment.readingCut_index
#print axioms Segment.readingCut_sameInputs
#print axioms Layout.alongCut_regular

end Hilbert16.CleanRoom
