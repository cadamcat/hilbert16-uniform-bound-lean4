import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.BoundedCompositeStartRoom
import Hilbert16.CleanRoom.Tools.CompositeFreeAnchors
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.RegularPrefixReceipt
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.StageAddedInputs
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.StartRoomRoomInRoot
import Hilbert16.CleanRoom.Tools.StartRoomThroughLift
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # The rooms of the bounded composite block

The start room of the composite block is the start room of the block of the
smaller family, read through the lift, which keeps its room in its hit scale;
the hit scale is visible against the inherited floor, and the uncut plain
prefix keeps the free domain of the active chart. The power room of the
composite block follows from its start room.
Source: `04-calculus.tex:1121–1125`, `05-elimination.tex:793–816,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- At the hits of a calculation, the anchors of the old chart hold the retained
free inputs of the anchors of the end. -/
theorem Segment.Hits.free_at_hits {X I E : Endpoint source} {C : Segment X I E} (hits : C.Hits)
    (c : ℕ) (j : Fin X.k) :
    X.anchors.point (C.index c) (Fin.natAdd X.n j) = E.anchors.point c (Fin.natAdd E.n (C.oldFree j)) := by
  have e := congrFun (hits.exact_hit c) (Fin.natAdd X.n j)
  simp only [Segment.input, Retention.project, Fin.append_right] at e
  rw [← e]
  exact Endpoint.inputAt_free_at C.earlier _ (C.retention.free j) (C.oldFree j) (by simp [Segment.oldFree])

/-- The composite start retains each free input of the active chart where the
block of the smaller family retains its image through the lift. -/
theorem bounded_composite_free_lift {X W' U' D I' V' X' J : Endpoint source}
    (C : Segment X X W') (VV : Segment W' U' D) (B : Segment D I' V') (later₁ : X'.Earlier U')
    {q₁ : Retention X X'} (ins₁ : VV.retention.sameInsertion q₁) (later₂ : J.Earlier I')
    {q₂ : Retention X' J} (ins₂ : B.retention.sameInsertion q₂) (hXW : X.k = W'.k) (j : Fin X.k) :
    (((C.retention.compose q₁).compose q₂).free j).val = (B.retention.free (VV.oldFree (Fin.cast hXW j))).val := by
  have hXX : X'.k = U'.k := later₁.counts.2
  have hD : X'.k = D.k := (later₁.trans VV.earlier).counts.2
  have hJ : J.k = I'.k := later₂.counts.2
  change (q₂.free (q₁.free (C.retention.free j))).val = _
  have c0 : C.retention.free j = j := Fin.ext (embedding_val_of_card rfl _ _)
  rw [c0]
  have h1 : (q₁.free j).val = (VV.retention.free (Fin.cast hXW j)).val :=
    (embedding_val_of_heq hXW hXX ins₁.2.1 j).symm
  have h2 := embedding_val_of_heq hD hJ ins₂.2.1 (q₁.free j)
  have e : Fin.cast hD (q₁.free j) = VV.oldFree (Fin.cast hXW j) := Fin.ext (by simp [Segment.oldFree, h1])
  rw [← h2, e]

set_option maxHeartbeats 4000000 in
/-- The start room and the power room of the composite block along its clock,
on the floor of the active chart, from the start room of the block of the
smaller family on the inherited floor, read through the room of the lift,
when the anchors of the composite start hold the free inputs of the anchors of
the end of the smaller block along its clock. -/
theorem bounded_composite_rooms {X W' U' D I' V' X' J : Endpoint source} {i : Fin (X.d+1)} {r : ℕ}
    (C : Segment X X W') (receipt : InductionCases.RegularPrefixReceipt C i r)
    (cuts : X.history.chain.cutsKeepSlices)
    (VV : Segment W' U' D) (hitsV : VV.Hits) {ρ : ℕ → ℝ} (roomV : VV.KeepsRoom ρ)
    (hpos : ∀ a, 0 < VV.hitScale ρ a)
    (B : Segment D I' V') {q₁ : Retention X X'} (R₁ : Segment X X' U')
    (ret₁ : R₁.retention = C.retention.compose q₁) (ins₁ : VV.retention.sameInsertion q₁)
    {q₂ : Retention X' J} (ins₂ : B.retention.sameInsertion q₂) (R₂ : Segment X J I')
    (ret₂ : R₂.retention = (R₁.extend VV.suffix).retention.compose q₂) {v : ℕ → ℕ}
    (freeAnchors : ∀ᶠ a in atTop, ∀ (j : Fin J.k) (j' : Fin I'.k), j'.val = j.val →
      J.anchors.point (J.indexAt I' R₂.earlier (I'.indexAt V' B.earlier (v a))) (Fin.natAdd J.n j) =
        I'.anchors.point (I'.indexAt V' B.earlier (v a)) (Fin.natAdd I'.n j'))
    (index : ∀ᶠ a in atTop, (R₂.extend B.suffix).index a = C.index (VV.index (B.index a)))
    (δ : NumericalWidth) (hτ : StrictMono (C.index ∘ VV.index))
    (visible : Visible (alongFloor δ (C.index ∘ VV.index) hτ) (VV.hitScale ρ))
    (hv : StrictMono v)
    (lower : B.retention.StartRoomAlong (I'.indexAt V' B.earlier ∘ v)
      ((alongFloor δ (C.index ∘ VV.index) hτ).value ∘ B.clock ∘ (I'.indexAt V' B.earlier ∘ v))) :
    (R₂.extend B.suffix).retention.StartRoomAlong (J.indexAt V' (R₂.extend B.suffix).earlier ∘ v)
      (δ.value ∘ (R₂.extend B.suffix).clock ∘ (J.indexAt V' (R₂.extend B.suffix).earlier ∘ v)) ∧
    ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn (J.anchors.point ∘ (J.indexAt V' (R₂.extend B.suffix).earlier ∘ v))
      (δ.value ∘ (R₂.extend B.suffix).clock ∘ (J.indexAt V' (R₂.extend B.suffix).earlier ∘ v)) pw
      (frozenSlice J.oldFree
        (J.anchors.point ∘ (J.indexAt V' (R₂.extend B.suffix).earlier ∘ v))) J.field.core.realDomain := by
  have hXW : X.k = W'.k := C.earlier.counts.2
  have hk : J.k = I'.k := R₂.earlier.counts.2
  have hs : StrictMono (I'.indexAt V' B.earlier ∘ v) := (Endpoint.indexAt_strictMono B.earlier).comp hv
  have start : (R₂.extend B.suffix).retention.StartRoomAlong (J.indexAt V' (R₂.extend B.suffix).earlier ∘ v)
      (δ.value ∘ (R₂.extend B.suffix).clock ∘ (J.indexAt V' (R₂.extend B.suffix).earlier ∘ v)) := by
    have le : ∀ᶠ a in atTop,
        δ.value ((R₂.extend B.suffix).clock (J.indexAt I' R₂.earlier (I'.indexAt V' B.earlier (v a)))) ≤
          (alongFloor δ (C.index ∘ VV.index) hτ).value (B.clock (I'.indexAt V' B.earlier (v a))) := by
      filter_upwards [bounded_composite_floor C VV B R₂ index δ hτ hv] with a ha
      have hcl := congrFun (bounded_composite_clock B R₂ v) a
      simp only [Function.comp_apply] at hcl
      rwa [hcl] at ha
    have vis : ∃ N : ℕ, ∀ᶠ a in atTop,
        ((alongFloor δ (C.index ∘ VV.index) hτ).value ∘ B.clock ∘ (I'.indexAt V' B.earlier ∘ v)) a ^ N ≤
          VV.hitScale ρ (B.clock ((I'.indexAt V' B.earlier ∘ v) a)) := by
      obtain ⟨N, _, bound⟩ := visible
      exact ⟨N, ((B.clock_strict.comp hs).tendsto_atTop.eventually bound).mono fun a ha =>
        ha.trans_eq (abs_of_pos (hpos _))⟩
    rw [bounded_composite_retention C VV B R₁ ret₁ R₂ ret₂, bounded_composite_clock B R₂ v]
    exact Retention.StartRoomAlong.of_later_block_room_along R₂.earlier hk
      (by filter_upwards [freeAnchors] with b hb j; exact hb j (Fin.cast hk j) rfl)
      VV roomV hitsV.strict (Eventually.of_forall fun c j => hitsV.free_at_hits c j) hXW
      (C.earlier.keepsFreeDomain receipt.uncut)
      (bounded_composite_free_lift C VV B R₁.earlier ins₁ R₂.earlier ins₂ hXW)
      B.initial.project_anchors B.clock_strict hs (fun a => (δ.positive _).le) le
      (Eventually.of_forall fun a => (alongFloor δ (C.index ∘ VV.index) hτ).small _) vis lower
  refine ⟨start, ?_⟩
  exact start.roomIn_root (R₂.extend B.suffix).initial cuts ((Endpoint.indexAt_strictMono _).comp hv)
    (fun a => δ.positive _) (fun a => δ.small _)

#print axioms Segment.Hits.free_at_hits
#print axioms bounded_composite_free_lift
#print axioms bounded_composite_rooms

end Hilbert16.CleanRoom
