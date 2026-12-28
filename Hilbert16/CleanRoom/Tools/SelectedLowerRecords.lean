import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.LayoutRestriction
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.MeasuredProductCut
import Hilbert16.CleanRoom.Tools.SelectedComparisonReceipts
/-! # The transverse record estimate on the selected product

The physical and record maps on the final product are exactly the
original maps, reindexed on the selected clock. Each transverse
power ball retains its fixed-free room; the differentiated feedback
estimate therefore holds on the same prescribed radius exponent.
Source: `05-elimination.tex:334–352,912–929,943–963`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' power loss accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e' r'} {ρ : ℕ → ℝ}
  {s : ℕ → ℕ} (hs : StrictMono s) {O : Set (Space E.n)} {F₀ : Set (Space E.k)}
  (cut : Stage.cuttable E.slots O F₀) (points : ∀ a, E.anchors.point (s a) ∈ productSet O F₀)
  {M' : Layout (V.extend (E.readingSegment hs cut points)) e' r'}

set_option backward.isDefEq.respectTransparency false in
/-- The selected layout retains the full differentiated lower-record
estimate, including admission of the inputs on its own domain. -/
theorem lowerRecords.selected_product (h : R.lowerRecords M ρ power loss accuracy)
    (hits : V.Hits) (hits' : (V.extend (E.readingSegment hs cut points)).Hits)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ V.hitScale ρ i)
    (anchor : M'.anchor = M.anchor ∘ s)
    (square : ∀ i, M'.square i = M.square (s i))
    (output : ∀ i, M'.output i = M.output (s i))
    (keepRoom : RoomIn E.anchors.point (V.hitScale ρ) power (frozenSlice V.oldFree E.anchors.point)
      E.field.core.realDomain → RoomIn E.anchors.point (V.hitScale ρ) power
      (frozenSlice V.oldFree E.anchors.point) (productSet O F₀)) :
    R.lowerRecords M' ρ power loss accuracy := by
  let S := E.readingSegment hs cut points
  let Z := (E.selectedCut hs cut points).endpoint
  let G := V.extend S
  intro thick
  obtain ⟨c,K,hc,hK,ev⟩ := h thick
  have room : RoomIn E.anchors.point (V.hitScale ρ) power (frozenSlice V.oldFree E.anchors.point)
      E.field.core.realDomain := by
    refine ⟨c,hc,?_⟩
    filter_upwards [ev] with a ha x hx
    apply M.includes_at a (z := M.anchor a) (rad := c * V.hitScale ρ a ^ power)
      (fun z hz => (ha z hz).1) (M.assemble_anchor hits a) hx.1
    exact hx.2
  have scale := V.hitScale_selected_product hs cut points (ρ := ρ)
  have keep : RoomIn Z.anchors.point (G.hitScale ρ) power (frozenSlice G.oldFree Z.anchors.point)
      Z.field.core.realDomain := by
    rw [scale]
    exact (keepRoom room).reindex hs.tendsto_atTop
  obtain ⟨d,hd,domain⟩ := M'.domain_of_cut_room (time := id) (z := M'.anchor)
    (Eventually.of_forall (M'.assemble_anchor hits')) keep
  have physical (a : ℕ) : M'.physical a = M.physical (s a) := by
    funext z j
    have read := congrFun (congrFun (square a) z) (Fin.castAdd e' j)
    simpa only [Layout.square,Fin.append_left] using read
  refine ⟨min c d,K,lt_min hc hd,hK,?_⟩
  filter_upwards [hs.tendsto_atTop.eventually ev,hs.tendsto_atTop.eventually nonneg,domain] with a ha hn hd'
  dsimp only
  change ∀ z ∈ ball (M'.anchor a) (min c d * G.hitScale ρ a ^ power), _
  intro z hz
  have mem : z ∈ M'.domain a := hd' (ball_subset_ball (mul_le_mul_of_nonneg_right
    (min_le_right _ _) (by rw [scale]; exact pow_nonneg hn _)) hz)
  rw [anchor,Function.comp_apply,scale] at hz
  have old := ha z (ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hn _)) hz)
  change z ∈ M'.domain a ∧ _
  refine ⟨mem,?_⟩
  rw [physical a,output a]
  change _ ∧ _ ∧ _
  have index : I.indexAt Z G.earlier a = I.indexAt E V.earlier (s a) := by
    change I.indexAt Z (V.earlier.trans S.earlier) a = _
    rw [Endpoint.indexAt_trans V.earlier S.earlier,(E.readingSegment_maps hs cut points).2]
    rfl
  rw [index]
  exact old.2

#print axioms lowerRecords.selected_product

end Hilbert16.CleanRoom.LiftRequest
