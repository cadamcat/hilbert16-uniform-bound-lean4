import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalCounts
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonEnd
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorModeration
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.NonstructuralStep
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CorrectedProductCut
import Hilbert16.CleanRoom.Tools.FixedThicknessCorrection
import Hilbert16.CleanRoom.Tools.MeasuredProductCut
import Hilbert16.CleanRoom.Tools.SelectedArgumentComparisons
import Hilbert16.CleanRoom.Tools.SelectedComparisonReceipts
import Hilbert16.CleanRoom.Tools.SelectedFinalComparison
import Hilbert16.CleanRoom.Tools.SelectedFixedProfile
import Hilbert16.CleanRoom.Tools.SelectedLiftComparisons
import Hilbert16.CleanRoom.Tools.SelectedLowerRecords
import Hilbert16.Retest.PrefixSupport
/-! # The common corrected thickness member on one selected product

Select one product simultaneously for the field and the physical
input comparison. All the prescribed inverse and derivative powers,
chronological comparisons, and the same accurate correction remain
valid on that product, exhibiting the same fixed profile of the
family. Source: `05-elimination.tex:636–685,870–909,931–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r order precision accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e r} {fixed : PrefixData J} {profile : PrefixData I}
  {N trial : ℕ → ℕ}
  {s : ℕ → ℕ} (hs : StrictMono s) {O : Set (Space E.n)} {F₀ : Set (Space E.k)}
  (cut : Stage.cuttable E.slots O F₀) (points : ∀ a, E.anchors.point (s a) ∈ productSet O F₀)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full corrected member retains its common profile and all
its prescribed powers after restriction of the final real product. -/
theorem FixedThicknessSelection.selected_product (calculus : Packages.FormulaPacketClosure source)
    (h : FixedThicknessSelection R V M fixed profile N order precision accuracy)
    (stored : V.StoredStart) (active : 0 < V.shape.length)
    (records : List.ofFn M.records = profile.recordOrder profile.shape.length)
    (extra : List.ofFn M.exogenous = profile.exogenousOrder profile.shape.length)
    (margin : (profile.powers profile.shape.length).availableSource < (profile.powers profile.shape.length).inverseSource)
    (keepRoom : ∀ pw, RoomIn E.anchors.point (V.hitScale R.ambientReferenceWidth) pw
      (frozenSlice V.oldFree E.anchors.point) E.field.core.realDomain →
        RoomIn E.anchors.point (V.hitScale R.ambientReferenceWidth) pw
          (frozenSlice V.oldFree E.anchors.point) (productSet O F₀)) :
    ∃ (M' : Layout (V.extend (E.readingSegment hs cut points)) e r),
      FixedThicknessSelection R (V.extend (E.readingSegment hs cut points)) M' fixed profile N order precision accuracy ∧
      M'.perm = M.perm ∧ M'.records = M.records ∧ M'.exogenous = M.exogenous ∧
      (V.extend (E.readingSegment hs cut points)).StoredStart ∧
      M'.anchor = M.anchor ∘ s ∧ (∀ i, M'.square i = M.square (s i)) ∧ (∀ i, M'.output i = M.output (s i)) := by
  let S := E.readingSegment hs cut points
  let G := V.extend S
  let ρ := R.ambientReferenceWidth
  let p := profile.powers profile.shape.length
  obtain ⟨keep,correct,_,invariant,bounds,chron,compare,valid⟩ := h
  have hits := correct.1.1
  obtain ⟨lim,unit⟩ := keep.common_scale calculus
  have nonneg := unit.mono fun _ h => h.1.le
  have controlled : M.Controlled profile ρ order none := ⟨hits,invariant,records,extra,bounds⟩
  have initialRoom : RoomIn E.anchors.point (V.hitScale ρ) p.availableSource
      (frozenSlice V.oldFree E.anchors.point) E.field.core.realDomain := by
    obtain ⟨c,hc,ev⟩ := M.room_of_bounds hits bounds
    exact ⟨c,hc,ev.mono fun i h x hx => h x hx.2 hx.1⟩
  obtain ⟨M',perm,recs,exos,hit,saved,bound,anchor,square,output⟩ :=
    M.measured_product_cut_with_maps hs cut points hits stored bounds lim unit le_rfl margin (keepRoom _ initialRoom)
  have control := M.controlled_selected_product hs cut points M' calculus controlled stored active recs exos unit bound
  have valid' : ∀ j c, G.changes[j]?=some c → G.validChange j c := by
    apply V.extend_valid S valid
    intro j c hc
    change ([.select,.narrow O F₀] : List (Change E.m E.k))[j]?=some c at hc
    have mem := List.mem_of_getElem? hc
    rcases List.mem_cons.mp mem with rfl | rest
    · trivial
    · obtain rfl := List.mem_singleton.mp rest
      trivial
  have regular : M'.Regular := by
    refine ⟨hit,control.2.1.2.1,valid',?_,?_⟩
    · have eq := V.extend_shape_empty (S := S) rfl
      have count : r = (V.extend (E.readingSegment hs cut points)).promotionCount := by
        rw [← Segment.promotion_sum,eq,V.promotion_sum]
        exact correct.1.count
      rw [count,Segment.promotionCount]
      apply congrArg List.length
      apply congrArg (fun f => (V.extend (E.readingSegment hs cut points)).changes.filter f)
      funext c
      cases c <;> rfl
    · obtain ⟨_,_,_,_,_,_,_,_,ev⟩ := bound
      exact ev.mono fun _ h => h.2.2.2.1
  have keep' : R.keeps M' := by
    obtain ⟨time,kept⟩ := keep
    exact ⟨time ∘ s,kept.product_cut hs cut points perm recs exos⟩
  have moderate : moderateOutput G ρ := by
    apply (G.chargesAtHits_iff ρ).mp
    intro γ seen
    have pos : ∀ᶠ i in atTop, 0 ≤ G.hitScale ρ i := by
      rw [V.hitScale_selected_product hs cut points]
      exact hs.tendsto_atTop.eventually nonneg
    exact control.2.1.moderate_at_hit pos γ seen
  refine ⟨M',?_,perm,recs,exos,saved,anchor,square,output⟩
  exact ⟨keep',correct.product_cut hs cut points regular perm recs exos anchor square output bound,
    moderate,control.2.1,bound,chron.selected_product hs cut points,
    compare.final_selected_product hs cut points nonneg (keepRoom _),valid'⟩

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full corrected member retains its common profile and all
its prescribed powers after restriction of the final real product. -/
theorem FixedThicknessMember.selected_product (calculus : Packages.FormulaPacketClosure source)
    (h : FixedThicknessMember R V M fixed profile N trial order precision accuracy)
    (stored : V.StoredStart) (active : 0 < V.shape.length)
    (records : List.ofFn M.records = profile.recordOrder profile.shape.length)
    (extra : List.ofFn M.exogenous = profile.exogenousOrder profile.shape.length)
    (margin : (profile.powers profile.shape.length).availableSource < (profile.powers profile.shape.length).inverseSource)
    (keepRoom : ∀ pw, RoomIn E.anchors.point (V.hitScale R.ambientReferenceWidth) pw
      (frozenSlice V.oldFree E.anchors.point) E.field.core.realDomain →
        RoomIn E.anchors.point (V.hitScale R.ambientReferenceWidth) pw
          (frozenSlice V.oldFree E.anchors.point) (productSet O F₀)) :
    ∃ (M' : Layout (V.extend (E.readingSegment hs cut points)) e r),
      FixedThicknessMember R (V.extend (E.readingSegment hs cut points)) M' fixed profile N trial order precision accuracy ∧
      M'.perm = M.perm ∧ M'.records = M.records ∧ M'.exogenous = M.exogenous ∧
      (V.extend (E.readingSegment hs cut points)).StoredStart ∧
      M'.anchor = M.anchor ∘ s ∧ (∀ i, M'.square i = M.square (s i)) ∧ (∀ i, M'.output i = M.output (s i)) := by
  obtain ⟨M',core,perm,recs,exos,saved,anchor,square,output⟩ :=
    h.selection.selected_product hs cut points calculus stored active records extra margin keepRoom
  have hits := h.2.1.1.1
  have unit := (h.1.common_scale calculus).2.mono fun _ h => h.1.le
  obtain ⟨keep',correct',moderate',invariant',bounds',_,_,valid'⟩ := core
  obtain ⟨_,_,_,_,_,lower,compare,tubes,args,_⟩ := h
  exact ⟨M',⟨keep',correct',moderate',invariant',bounds',
    lower.selected_product hs cut points hits correct'.1.1 unit anchor square output (keepRoom _),
    compare.selected_product hs cut points unit (keepRoom _),
    tubes.selected_product hs cut points,args.selected_product hs cut points calculus,valid'⟩,
    perm,recs,exos,saved,anchor,square,output⟩

#print axioms FixedThicknessSelection.selected_product
#print axioms FixedThicknessMember.selected_product

end Hilbert16.CleanRoom.LiftRequest
