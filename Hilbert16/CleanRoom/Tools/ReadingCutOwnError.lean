import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.MeasuredMemberCut
/-! # The own-start record error through a final cut

A selected product cut of the final chart reads the chart as it is and selects
its anchors along a subsequence. The records of the carried layout at the
anchors of the cut are those of the layout at the selected anchors, and the
anchors of the start are read at the same selected indices. So a record accuracy
at the anchors of the start holds after the cut.
Source: `05-elimination.tex:598–605,678–679,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option backward.isDefEq.respectTransparency false in
/-- The record accuracy at the anchors of the start holds after a final cut. -/
theorem Layout.readingCut_own_error (calculus : Packages.FormulaPacketClosure source) {X J E : Endpoint source}
    {C : Segment X J E} {e r : ℕ} (L : Layout C e r) {t : ℕ → ℕ} (ht : StrictMono t)
    {U : Set (Space E.n)} {W : Set (Space E.k)} (cut : Stage.cuttable E.slots U W)
    (points : ∀ a, E.anchors.point (t a) ∈ productSet U W) {ρ : ℕ → ℝ} {accuracy : ℕ}
    (own : L.RecordError (C.hitScale ρ) (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j))
      accuracy) :
    (L.readingCut calculus ht cut points).RecordError ((C.extend (E.readingSegment ht cut points)).hitScale ρ)
      (fun a j => J.anchors.point (J.indexAt (E.selectedCut ht cut points).endpoint
        (C.extend (E.readingSegment ht cut points)).earlier a) ((L.readingCut calculus ht cut points).records j))
      accuracy := by
  let S := E.readingSegment ht cut points
  let Z := (E.selectedCut ht cut points).endpoint
  let G := C.extend S
  have input : G.atStart = C.atStart := by
    rw [Segment.extend_atStart,show S.atStart = id from (E.readingSegment_maps ht cut points).1,
      Function.comp_id]
  have refIndex : J.indexAt Z G.earlier = J.indexAt E C.earlier ∘ t := by
    change J.indexAt Z (C.earlier.trans S.earlier) = _
    rw [Endpoint.indexAt_trans C.earlier S.earlier,(E.readingSegment_maps ht cut points).2]
  obtain ⟨K, hK, ev⟩ := own
  refine ⟨K, hK, ?_⟩
  filter_upwards [ht.tendsto_atTop.eventually ev] with a ha
  change ‖(fun j => G.atStart (Z.anchors.point a) (L.records j)) -
      (fun j => J.anchors.point (J.indexAt Z G.earlier a) (L.records j))‖ ≤
    K * ρ (J.indexAt Z G.earlier a) ^ accuracy
  rw [input, refIndex]
  exact ha

#print axioms Layout.readingCut_own_error

end Hilbert16.CleanRoom
