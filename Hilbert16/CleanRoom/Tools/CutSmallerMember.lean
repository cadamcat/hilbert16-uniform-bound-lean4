import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NonstructuralStep
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompositeComparisons
import Hilbert16.CleanRoom.Tools.MeasuredMemberCut
import Hilbert16.CleanRoom.Tools.MemberAlongCut
import Hilbert16.Retest.PrefixSupport
/-! # A member of the smaller family on its reading cut, read in the composed scale

A selected product cut at the end of a calculation reads the hit scale of the
calculation along the selected anchors, has no restriction and admissible
changes when the calculation has them, keeps the leading shapes, and keeps the
exogenous anchors of a layout carried along it. After a replay which keeps the
anchors of the realization, the width of the smaller family read along the
clock of a member is the width of the realization read along the composed
clock, so a Jacobian bound in the one scale is a Jacobian bound in the other.
Source: `05-elimination.tex:233–245,598–605,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A Jacobian bound holds in any scale which is eventually equal to its own. -/
theorem Layout.JacobianBound.congr_scale {X I E : Endpoint source} {C : Segment X I E} {e r : ℕ}
    {L : Layout C e r} {time : ℕ → ℕ} {point : ℕ → Space (X.n + e)} {σ ρ : ℕ → ℝ} {loss : ℕ}
    (h : L.JacobianBound time point σ loss) (same : ∀ᶠ i in atTop, σ i = ρ i) :
    L.JacobianBound time point ρ loss := by
  obtain ⟨K, hK, ev⟩ := h
  refine ⟨K, hK, ?_⟩
  filter_upwards [ev, same] with i hi hs
  rw [← hs]
  exact hi

namespace Segment

variable {X I E : Endpoint source} (C : Segment X I E) {t : ℕ → ℕ} (ht : StrictMono t)
  {U : Set (Space E.n)} {W : Set (Space E.k)} (cut : Stage.cuttable E.slots U W)
  (points : ∀ a, E.anchors.point (t a) ∈ productSet U W)

/-- The hit scale after the reading cut is the hit scale along the selected anchors. -/
theorem readingCut_hitScale (ρ : ℕ → ℝ) :
    (C.extend (E.readingSegment ht cut points)).hitScale ρ = C.hitScale ρ ∘ t := by
  change ρ ∘ I.indexAt _ (C.earlier.trans (E.readingSegment ht cut points).earlier) = _
  rw [Endpoint.indexAt_trans C.earlier (E.readingSegment ht cut points).earlier,
    (E.readingSegment_maps ht cut points).2]
  rfl

/-- The calculation followed by the reading cut has no restriction when the
calculation has none. -/
theorem readingCut_noRestriction (noC : C.noRestriction) :
    (C.extend (E.readingSegment ht cut points)).noRestriction := by
  intro j h
  have read : Shape.restrict j ∈ (C.extend (E.readingSegment ht cut points)).shape :=
    List.mem_filterMap.mpr ⟨.restrict j, h, rfl⟩
  rw [C.readingCut_shape ht cut points] at read
  obtain ⟨c, hc, eq⟩ := List.mem_filterMap.mp read
  cases c <;> simp [Change.shape] at eq
  subst j
  exact noC _ hc

/-- The calculation followed by the reading cut has admissible changes when the
calculation has them. -/
theorem readingCut_valid (valid : ∀ j c, C.changes[j]? = some c → C.validChange j c) :
    ∀ j c, (C.extend (E.readingSegment ht cut points)).changes[j]? = some c →
      (C.extend (E.readingSegment ht cut points)).validChange j c := by
  apply C.extend_valid (E.readingSegment ht cut points) valid
  intro j c seen
  have mem : c ∈ [.select, .narrow U W] := List.mem_of_getElem? seen
  rcases List.mem_cons.mp mem with rfl | rest
  · trivial
  · obtain rfl := List.mem_singleton.mp rest
    trivial

/-- The leading shapes of the calculation followed by the reading cut are those
of the calculation. -/
theorem readingCut_take_shapes (count : ℕ) :
    ((C.extend (E.readingSegment ht cut points)).changes.take count).filterMap Change.shape =
      (C.changes.take count).filterMap Change.shape := by
  rw [C.extend_changes, List.take_append, List.filterMap_append]
  have quiet : ([.select, .narrow U W] : List (Change E.m E.k)).filterMap Change.shape = [] := rfl
  have none : (((E.readingSegment ht cut points).changes.map
      (Change.cast C.sameFlag.symm C.sameFree.symm)).take (count - C.changes.length)).filterMap
        Change.shape = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro c hc
    exact List.filterMap_eq_nil_iff.mp (Change.filterMap_cast_empty C.sameFlag.symm C.sameFree.symm quiet)
      c (List.mem_of_mem_take hc)
  rw [none, List.append_nil]

end Segment

/-- A layout carried along the reading cut keeps the exogenous anchors. -/
theorem Layout.ExogenousAnchorsKept.readingCut (calculus : Packages.FormulaPacketClosure source)
    {X J E : Endpoint source} {C : Segment X J E} {e r : ℕ} {L : Layout C e r}
    (kept : L.ExogenousAnchorsKept) {t : ℕ → ℕ} (ht : StrictMono t) {U : Set (Space E.n)}
    {W : Set (Space E.k)} (cut : Stage.cuttable E.slots U W)
    (points : ∀ a, E.anchors.point (t a) ∈ productSet U W) :
    (L.readingCut calculus ht cut points).ExogenousAnchorsKept := by
  let S := E.readingSegment ht cut points
  let Z := (E.selectedCut ht cut points).endpoint
  let G := C.extend S
  have input : G.atStart = C.atStart := by
    rw [Segment.extend_atStart, show S.atStart = id from (E.readingSegment_maps ht cut points).1] <;> rfl
  have refIndex : J.indexAt Z G.earlier = J.indexAt E C.earlier ∘ t := by
    change J.indexAt Z (C.earlier.trans S.earlier) = _
    rw [Endpoint.indexAt_trans C.earlier S.earlier, (E.readingSegment_maps ht cut points).2]
  filter_upwards [ht.tendsto_atTop.eventually kept] with a eq
  intro j
  change G.atStart (Z.anchors.point a) (L.exogenous j) =
    J.anchors.point (J.indexAt Z G.earlier a) (L.exogenous j)
  rw [input, refIndex]
  exact eq j

/-- After a replay which keeps the anchors of the realization, the width of the
smaller family along the clock of a member is the width of the realization along
the composed clock. -/
theorem Segment.extend_width_same {X J₁ K Z : Endpoint source} (G : Segment X J₁ K) (S : Segment K K Z)
    {w : StageWidth J₁} (keptG : J₁.AnchorsKept K G.earlier) {u : StageWidth K}
    (eqU : EqOn (u.current K) (w.current J₁ ∘ J₁.inputAt K G.earlier) K.field.core.realDomain) :
    ∀ᶠ i in atTop, S.hitScale (u.current K ∘ K.anchors.point) i =
      (G.extend S).hitScale (w.current J₁ ∘ J₁.anchors.point) i := by
  have tendS : Tendsto (K.indexAt Z S.earlier) atTop atTop := (Endpoint.indexAt_strictMono _).tendsto_atTop
  filter_upwards [tendS.eventually keptG] with i hk
  have split : J₁.indexAt Z (G.extend S).earlier i = J₁.indexAt K G.earlier (K.indexAt Z S.earlier i) := by
    change J₁.indexAt Z (G.earlier.trans S.earlier) i = _
    rw [Endpoint.indexAt_trans]
    rfl
  change u.current K (K.anchors.point (K.indexAt Z S.earlier i)) =
    w.current J₁ (J₁.anchors.point (J₁.indexAt Z (G.extend S).earlier i))
  rw [eqU (K.anchors.admissible _), Function.comp_apply, hk, split]

#print axioms Layout.JacobianBound.congr_scale
#print axioms Segment.readingCut_hitScale
#print axioms Segment.readingCut_noRestriction
#print axioms Segment.readingCut_valid
#print axioms Segment.readingCut_take_shapes
#print axioms Layout.ExogenousAnchorsKept.readingCut
#print axioms Segment.extend_width_same

end Hilbert16.CleanRoom
