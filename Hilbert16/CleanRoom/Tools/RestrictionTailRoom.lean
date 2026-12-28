import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionThrough
/-! # Exact hits after selecting and narrowing the last product room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} (E : Endpoint source)
  {s : ℕ → ℕ} (hs : StrictMono s) {U : Set (Space E.n)} {W : Set (Space E.k)}
  (cut : Stage.cuttable E.slots U W) (points : ∀ a, E.anchors.point (s a) ∈ productSet U W)

theorem readingSegment_plain : (E.readingSegment hs cut points).Plain := ⟨rfl,rfl⟩

theorem readingSegment_input : (E.readingSegment hs cut points).input = id := by
  funext x
  change (Retention.identity E).project ((E.readingSegment hs cut points).atStart x) = x
  rw [E.readingSegment_maps hs cut points |>.1]
  exact Retention.identity_project E x

theorem readingSegment_index : (E.readingSegment hs cut points).index = s := by
  funext a
  change E.indexAt (E.selectedCut hs cut points).endpoint (E.readingSegment hs cut points).earlier a = s a
  exact congrFun (E.readingSegment_maps hs cut points).2 a

set_option backward.isDefEq.respectTransparency false in
/-- The selected cut retains all slot values, scales, free coordinates,
and exact hits; it admits the whole new product room. -/
theorem readingSegment_hits : (E.readingSegment hs cut points).Hits := by
  let V := (E.selectedCut hs cut points).endpoint
  let S := E.readingSegment hs cut points
  have input := E.readingSegment_input hs cut points
  have clock := E.readingSegment_index hs cut points
  refine ⟨le_rfl,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · rw [input]
    exact analyticOnNhd_id
  · intro x hx
    rw [input]
    exact (cut.choose 0).2.2.2 hx
  · intro x hx i
    rw [input]
    have eq := recutField_restriction U W E.field (cut.choose 0) (cut.choose_spec.complex 0)
    exact congrFun (eq.scale x hx) i
  · intro x hx j
    rw [input]
    rfl
  · intro i x hx
    rw [input]
    rfl
  · rw [clock]
    exact hs
  · intro a
    rw [input,clock]
    rfl

/-- Selection and a final product restriction leave the actual
terminal coefficient array unchanged. -/
theorem selectedCut_zero (i : Fin (E.d+1)) (h : (E.slots i).core.tree.array.IsZero) :
    (((E.selectedCut hs cut points).endpoint).slots i).core.tree.array.IsZero := h

theorem selectedCut_through (h : E.history.Through) : (E.selectedCut hs cut points).endpoint.history.Through := by
  let S := E.readingSegment hs cut points
  apply S.earlier.through_of_hit _ h
  intro a
  rw [show E.inputAt _ S.earlier = id from (E.readingSegment_maps hs cut points).1,
    (E.readingSegment_maps hs cut points).2]
  rfl

#print axioms readingSegment_hits
#print axioms selectedCut_zero
#print axioms selectedCut_through

end Hilbert16.CleanRoom.Endpoint
