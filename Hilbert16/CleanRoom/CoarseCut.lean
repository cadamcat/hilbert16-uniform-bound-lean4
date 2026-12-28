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
import Hilbert16.CleanRoom.CoarseProduct
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.EmptyRecords
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.IdentityLayout
import Hilbert16.CleanRoom.IdentityPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedReadings
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.UnchangedLayout
import Hilbert16.CleanRoom.UnchangedProfile
import Hilbert16.CleanRoom.UnchangedSteps
import Hilbert16.CleanRoom.WidthScale
/-! # Selection and restriction at an immediate coarse exit

The reference inputs of the retained chart are selected together
with the real product. The output reads the original independent
variables through that same projection at every point of the cut.
Source: `05-elimination.tex:35–58,636–673,687–705`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention.Starts

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X J : Endpoint source}
  {p : Retention X J} {s t : ℕ → ℕ} (start : p.Starts s) (ht : StrictMono t)
  {U : Set (Space J.n)} {W : Set (Space J.k)} (cut : Stage.cuttable J.slots U W)
  (points : ∀ a, J.anchors.point (t a) ∈ productSet U W)

def restricted (start : p.Starts s) {t : ℕ → ℕ} (ht : StrictMono t)
    {U : Set (Space J.n)} {W : Set (Space J.k)} (cut : Stage.cuttable J.slots U W)
    (points : ∀ a, J.anchors.point (t a) ∈ productSet U W) : Segment X J (J.selectedCut ht cut points).endpoint where
  retention := p
  clock := s
  initial := start
  earlier := (J.readingSegment ht cut points).earlier
  sameFlag := rfl
  sameFree := rfl
  changes := [.select, .narrow U W]
  expands := (J.readingSegment ht cut points).expands

theorem restricted_hits
    (project : ∀ a, p.project (J.anchors.point (t a)) = X.anchors.point (s (t a)))
    (reads : ∀ x ∈ productSet U W, p.reads x) :
    (start.restricted ht cut points).Hits := by
  let C := start.restricted ht cut points
  have eq : C.atStart = id := (J.readingSegment_maps ht cut points).1
  have clock : J.indexAt _ C.earlier = t := (J.readingSegment_maps ht cut points).2
  apply C.hits_of_image
  · intro x hx
    change p.reads (C.atStart x)
    rw [eq]
    exact reads x hx
  · intro a
    change p.project (C.atStart (J.anchors.point (t a))) =
      X.anchors.point (s (J.indexAt _ C.earlier a))
    rw [eq, clock]
    exact project a

theorem restricted_regular (i : Fin (X.d + 1)) (w : StageWidth J) (M order : ℕ)
    (calculus : Packages.FormulaPacketClosure source)
    (reg : w.Regular J) (power : 1 ≤ pw) (literal : p.LiteralStart s)
    (project : ∀ a, p.project (J.anchors.point (t a)) = X.anchors.point (s (t a)))
    (onChart : ∀ x ∈ productSet U W, p.reads x ∧ 0 < w.current J x ∧
      |(J.slots (p.slot i)).value x| ≤ w.current J x ^ M)
    (room : RoomIn (J.anchors.point ∘ t) (w.current J ∘ J.anchors.point ∘ t) pw
      (frozenSlice p.free (J.anchors.point ∘ t)) (productSet U W)) :
    let C := start.restricted ht cut points
    ∀ accuracy, Reached source fun E =>
      ∃ (V : Segment X J E) (e : ℕ) (L : Layout V e 0),
        CoarseMember i (Segment.identity X) [] .nil (Layout.identity X).records
          p s w M order accuracy (C.unchangedProfile pw) V L := by
  intro C accuracy
  let E := (J.selectedCut ht cut points).endpoint
  have eq : C.atStart = id := (J.readingSegment_maps ht cut points).1
  have clock : J.indexAt E C.earlier = t := (J.readingSegment_maps ht cut points).2
  have same : J.SameInputs E := by
    refine ⟨C.earlier, rfl, ?_⟩
    change ∀ x j, C.atStart x j = x j
    rw [eq]
    exact fun _ _ => rfl
  have empty : C.shape = [] := rfl
  have hit : C.Hits := start.restricted_hits ht cut points project fun x hx => (onChart x hx).1
  let L := C.unchangedLayout same empty
  have valid : L.Regular := Segment.regular_on_cut (C := C) (U := U) (W := W)
    same empty hit rfl
  let ρ := w.current J ∘ J.anchors.point
  have radius : C.hitScale ρ = ρ ∘ t := by rw [Segment.hitScale, clock]
  have lim : Tendsto (C.hitScale ρ) atTop (𝓝 0) := by
    rw [radius]
    exact reg.vanishes.2.comp ht.tendsto_atTop
  have units : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1 := by
    refine Eventually.and ?_ (lim.eventually (ge_mem_nhds one_pos))
    rw [radius]
    exact ht.tendsto_atTop.eventually reg.vanishes.1
  have inside : RoomIn E.anchors.point (C.hitScale ρ) pw (frozenSlice C.oldFree E.anchors.point)
      E.field.core.realDomain := by
    rw [radius]
    exact room
  have paid : C.chargesAtHits ρ := by
    intro γ seen
    change γ ∈ ([] : List (Space J.m)) at seen
    cases seen
  have bounds := Segment.unchanged_controlled calculus same empty hit valid.2.1 paid lim
    units power inside order
  have aligned : C.ReferenceAligned := by
    apply Eventually.of_forall
    intro a
    change C.atStart (J.anchors.point (t a)) = J.anchors.point (J.indexAt E C.earlier a)
    exact (congrFun eq (J.anchors.point (t a))).trans
      (congrArg J.anchors.point (congrFun clock a).symm)
  apply E.reached
  refine ⟨C, _, L, Segment.coarse_identity_member i w reg M accuracy empty literal valid
    (L.exogenousAnchorsKept_of_aligned aligned) ?_ bounds⟩
  intro x hx
  rw [eq]
  obtain ⟨_, pos, bound⟩ := onChart x hx
  refine ⟨pos, ?_⟩
  have value := C.earlier.slot (p.slot i) (C.outputSlot i valid.1.slots) rfl x hx
  change (E.slots (C.outputSlot i valid.1.slots)).value x = (J.slots (p.slot i)).value (C.atStart x)
    at value
  rw [eq] at value
  rw [value]
  exact bound

#print axioms restricted_hits
#print axioms restricted_regular

end Hilbert16.CleanRoom.Retention.Starts
