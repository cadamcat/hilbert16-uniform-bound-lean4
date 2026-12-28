import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
import Hilbert16.CleanRoom.Tools.RoomAcross
import Hilbert16.CleanRoom.Tools.RoomAcrossOfSlice
import Hilbert16.CleanRoom.Tools.SelectedComparisonReceipts
/-! # Room and inverse records on a selected product

A final cofinal product restriction retains an already prescribed room on
the slice with only the original free inputs fixed. The square and record
maps agree at every value of the remaining free inputs, so the same inverse
record estimate persists. Source: `05-elimination.tex:495–506,636–673`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} {C : Segment X I E} (L : Layout C e r)
  {s : ℕ → ℕ} (hs : StrictMono s) {O : Set (Space E.n)} {W : Set (Space E.k)}
  (cut : Stage.cuttable E.slots O W) (points : ∀ a, E.anchors.point (s a) ∈ productSet O W)
  {M : Layout (C.extend (E.readingSegment hs cut points)) e r} {ρ : ℕ → ℝ} {π accuracy : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The measured source room and pointwise inverse record bound persist at
all retained values of the added free inputs under the selected product. -/
theorem selected_product_across (hits : C.Hits) (perm : M.perm = L.perm) (records : M.records = L.records)
    (pos : ∀ᶠ a in atTop, 0 < C.hitScale ρ a)
    (room : L.RoomAcrossAdded (C.hitScale ρ) π) (bound : L.RecordsAcrossAdded (C.hitScale ρ) π accuracy)
    (keep : RoomIn E.anchors.point (C.hitScale ρ) π
      (frozenSlice (fun j => C.oldFree (X.oldFree j)) E.anchors.point) E.field.core.realDomain →
        RoomIn E.anchors.point (C.hitScale ρ) π
          (frozenSlice (fun j => C.oldFree (X.oldFree j)) E.anchors.point) (productSet O W)) :
    M.RoomAcrossAdded ((C.extend (E.readingSegment hs cut points)).hitScale ρ) π ∧
      M.RecordsAcrossAdded ((C.extend (E.readingSegment hs cut points)).hitScale ρ) π accuracy := by
  let S := E.readingSegment hs cut points
  let Z := (E.selectedCut hs cut points).endpoint
  let C' := C.extend S
  obtain ⟨input, idx⟩ := E.readingSegment_maps hs cut points
  change S.atStart = id at input
  have hit := hits.extend (E.readingSegment_hits hs cut points) (E.readingSegment_plain hs cut points)
  have scale := C.hitScale_selected_product hs cut points (ρ := ρ)
  have index : C'.index = C.index ∘ s := by rw [C.extend_index S, idx]
  have frozen (a : ℕ) : M.frozenValue a = L.frozenValue (s a) := by
    change X.field.freeInput (X.anchors.point (C'.index a)) = _
    rw [index]
    rfl
  have anchor (a : ℕ) : M.anchor a = L.anchor (s a) := by
    funext j
    change Z.anchors.point a (M.perm (Fin.castAdd X.k j)) = _
    rw [perm]
    rfl
  have assembled (g : Space X.k) : M.assembleAt g = L.assembleAt g := by
    funext z i
    change Fin.append z g (M.perm.symm i) = Fin.append z g (L.perm.symm i)
    rw [perm]
    rfl
  have square (g : Space X.k) : M.squareAt g = L.squareAt g := by
    funext z
    change Fin.append (X.field.ordinaryInput (C'.input (M.assembleAt g z))) (unknownBlock z) =
      Fin.append (X.field.ordinaryInput (C.input (L.assembleAt g z))) (unknownBlock z)
    rw [assembled, C.extend_input S, Function.comp_apply, input]
    rfl
  have output (g : Space X.k) : M.outputAt g = L.outputAt g := by
    funext z j
    change C'.atStart (M.assembleAt g z) (M.records j) = C.atStart (L.assembleAt g z) (L.records j)
    rw [assembled, records, C.extend_atStart S, Function.comp_apply, input]
    rfl
  obtain ⟨c, hc, hroom⟩ := L.room_of_roomAcross (fr := X.oldFree) hits room
  have chartRoom : RoomIn E.anchors.point (C.hitScale ρ) π
      (frozenSlice (fun j => C.oldFree (X.oldFree j)) E.anchors.point) E.field.core.realDomain :=
    ⟨c, hc, hroom.mono fun _ ha _ hx => ha _ hx.2 (mem_ball.mp hx.1)⟩
  constructor
  · apply M.roomAcross_of_roomIn (fr := X.oldFree) hit
    · rw [scale]
      exact (keep chartRoom).reindex hs.tendsto_atTop
    · rw [scale]
      exact hs.tendsto_atTop.eventually pos
  · obtain ⟨d, K, hd, hK, hb⟩ := bound
    refine ⟨d, K, hd, hK, ?_⟩
    filter_upwards [hs.tendsto_atTop.eventually hb] with a ha g held near z hz inside inv
    rw [scale] at near hz ⊢
    rw [frozen] at held near
    rw [anchor] at hz
    rw [square] at inv
    rw [assembled] at inside
    have old : L.assembleAt g z ∈ E.field.core.realDomain := by
      have member := S.earlier.inside (L.assembleAt g z) inside
      change S.atStart (L.assembleAt g z) ∈ E.field.core.realDomain at member
      rwa [input] at member
    simpa only [pointRecords, square, output, Function.comp_apply] using ha g held near z hz old inv

#print axioms selected_product_across

end Hilbert16.CleanRoom.Layout
