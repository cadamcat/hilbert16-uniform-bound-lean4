import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.CarriedTools
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CompareAdmit
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FillHit
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftOpenPromotion
import Hilbert16.CleanRoom.LiftPlaced
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PlaceSelected
import Hilbert16.CleanRoom.PlacedHitRoom
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionPlaced
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectAdjustment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.Tools.RoomAcross
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.Retest.PrefixSupport
/-! # Placed hits and the promotion opening on the slice of a chosen family

Placing the center hit in the common coordinates keeps power balls in both
charts on the slice of a chosen family of the free inputs, from the room of the
lower layout across the others; the promotion opening then has its rooms on
that slice, as the thickness opening does. A room on the slice of a family
gives the room on the slice of any larger family.
Source: `05-elimination.tex:233–245,254–262,387–400,425–435,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Holding more free inputs gives a smaller slice. -/
theorem frozenSlice_subset_comp {n k k₀ k₁ : ℕ} (free : Fin k₀ → Fin k) (fr : Fin k₁ → Fin k₀)
    (a : ℕ → Space (n + k)) (i : ℕ) :
    frozenSlice free a i ⊆ frozenSlice (fun j => free (fr j)) a i :=
  fun _ hx j => hx (fr j)

/-- A room on a slice gives the room on any smaller slice. -/
theorem RoomIn.slice_mono {N : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {pw : ℕ}
    {s s' : ℕ → Set (Space N)} {U : Set (Space N)} (h : RoomIn a ρ pw s' U) (sub : ∀ i, s i ⊆ s' i) :
    RoomIn a ρ pw s U := by
  obtain ⟨c, hc, ev⟩ := h
  exact ⟨c, hc, ev.mono fun i hi x hx => hi ⟨hx.1, sub i hx.2⟩⟩

variable {T : Type} {m k n e r l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I Y J D W : Endpoint source}
  {C : Segment Y J D}

namespace CommonInputs

variable (p : CommonInputs J W l)

/-- Both charts admit power balls after placing the center hit in the
common coordinates. Only the selected center indices are used. -/
theorem placedHit_rooms_sel (L : Layout C e r) (hC : C.Hits)
    {ρ : ℕ → ℝ}     {kF : ℕ} {fr : Fin kF → Fin Y.k} {π : ℕ} (room : L.RoomAcross fr ρ π) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (hIJ : I.Earlier J) (kept : I.KeepsFreeDomain W)
    (time : ℕ → ℕ) (ht : Tendsto time atTop atTop)
    (aligned : ∀ᶠ i in atTop, p.project (W.anchors.point i) =
      J.anchors.point (J.indexAt D C.earlier (time i)))
    (frozen : Fin kF → Fin W.k) (same : ∀ j, (frozen j).val = (C.retention.free (fr j)).val)
    {pw : ℕ} (hpw : π ≤ pw) :
    let a := p.placedHit C.earlier time
    RoomIn a (ρ ∘ time) pw (frozenSlice frozen a) W.field.core.realDomain ∧
      RoomIn a (ρ ∘ time) pw (frozenSlice frozen a) (p.project ⁻¹' J.field.core.realDomain) := by
  have unit' := unit.mono (fun _ hu => And.intro hu.1.le hu.2)
  have center := L.transported_room_across hC room unit C.earlier (fun j => C.retention.free (fr j))
    (fun j => ⟨j, by simp [Segment.oldFree]⟩) hpw
  let a := p.placedHit C.earlier time
  have eq (i : ℕ) : p.project (a i) = (J.inputAt D C.earlier ∘ D.anchors.point) (time i) :=
    p.project_replaceCommon _ _
  have pulled := p.roomIn_project (slice := frozenSlice frozen a) time ht center
    (Eventually.of_forall eq)
    (Eventually.of_forall fun i _ hy => p.project_frozenSlice _ _ same (eq i) hy) unit'
  exact ⟨p.room_of_project hIJ kept (p.placedHit_tracks C.earlier time ht aligned)
    pulled (ht.eventually unit'), pulled⟩

end CommonInputs

/-- The selected common coordinates now equal the image of the final
center anchors under the center history. -/
theorem CommonInputs.place_selected_sel (p : CommonInputs J W l)
    (L : Layout C e r) (hC : C.Hits)
    {ρ : ℕ → ℝ}     {kF : ℕ} {fr : Fin kF → Fin Y.k} {π : ℕ} (room : L.RoomAcross fr ρ π) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (hIJ : I.Earlier J) (hIW : I.Earlier W) (kept : I.KeepsFreeDomain W)
    (time : ℕ → ℕ) (ht : Tendsto time atTop atTop)
    (aligned : ∀ᶠ i in atTop, p.project (W.anchors.point i) =
      J.anchors.point (J.indexAt D C.earlier (time i)))
    (frozen : Fin kF → Fin W.k) (same : ∀ j, (frozen j).val = (C.retention.free (fr j)).val) :
    ∃ (s : ℕ → ℕ) (B' : PacketRegimeWitness W.field.core) (H' : StageHistory source W.slots B')
      (S : Segment W W H'.endpoint),
      StrictMono s ∧ (S.retention = Retention.identity W ∧ S.clock = id) ∧ S.changes = [.select, .adjust] ∧
      W.indexAt H'.endpoint S.earlier = s ∧ W.inputAt H'.endpoint S.earlier = id ∧
      B'.point = p.placedHit C.earlier time ∘ s ∧
      (∀ a, p.project (B'.point a) = J.inputAt D C.earlier (D.anchors.point (time (s a)))) ∧
      ∀ pw, π ≤ pw →
        RoomIn B'.point (ρ ∘ time ∘ s) pw (frozenSlice frozen B'.point) W.field.core.realDomain ∧
        RoomIn B'.point (ρ ∘ time ∘ s) pw (frozenSlice frozen B'.point)
          (p.project ⁻¹' J.field.core.realDomain) := by
  have tr := p.placedHit_tracks C.earlier time ht aligned
  have fix := p.placedHit_fixed C.earlier time hIJ hIW aligned
  have rooms := fun pw (hpw : π ≤ pw) =>
    p.placedHit_rooms_sel L hC room unit hIJ kept time ht aligned frozen same hpw
  have inside := (rooms π le_rfl).1.centers (frozenSlice_anchor _ _)
    (ht.eventually (unit.mono fun _ h => h.1))
  obtain ⟨s, B', H', S, hs, eq, plain, ch, idx, inp⟩ :=
    W.history.select_adjustment tr inside fix
  refine ⟨s, B', H', S, hs, plain, ch, idx, inp, eq, ?_, ?_⟩
  · intro a
    rw [eq, Function.comp_apply, placedHit, project_replaceCommon]
  · intro pw hpw
    rw [eq]
    obtain ⟨rW, rJ⟩ := rooms pw hpw
    exact ⟨rW.comp hs.tendsto_atTop, rJ.comp hs.tendsto_atTop⟩

namespace LiftRequest

variable {X : Endpoint source} {L : Layout C e r} (R : LiftRequest X I L)

set_option maxHeartbeats 1500000 in
theorem promotion_placed_sel (calculus : Packages.FormulaPacketClosure source)
    {d l : ℕ} {a : Space l} {q : Promotion l I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d a q ξ) (depth : ℕ) {cnt : ℕ} (γ : Fin cnt → Space I.m)
    (nonneg : ∀ i, 0 ≤ exponentOfCoordinates I.m (γ i)) {powers : Powers} {order : ℕ}
    (moderate : R.Moderate powers order) {kF : ℕ} {fr : Fin kF → Fin X.k}
    [room : R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] :
    ∃ (TW : Type) (mW kW nW dW : ℕ) (FW : FlagSignature mW kW) (bW : Space nW)
      (YW : Fin (dW + 1) → RealPacketField TW FW nW bW) (BW : PacketRegimeWitness (YW 0).core)
      (HW : StageHistory source YW BW) (V : Segment X I HW.endpoint) (time : ℕ → ℕ)
      (extra : List (Change I.m I.k)) (p : CommonInputs J HW.endpoint R.mode.fresh)
      (proj : CommonInputs J I 1),
      V.retention = R.retention ∧ V.clock = R.clock ∧ R.mode.reorder [] ∧ V.StoredStart ∧
      extra.length = cnt + I.n ∧
      (∀ c ∈ extra, c.Auxiliary) ∧
      V.changes = reverseBlock J.n (I.d + 1) I.m I.k depth ++ extra ++ [.select] ++
        [R.mode.withStored (I.d + 1 + (cnt + I.n))] ++ [.select, .adjust] ∧
      (∀ j c, V.changes[j]? = some c → V.validChange j c) ∧
      StrictMono time ∧ (∀ t, I.indexAt HW.endpoint V.earlier t = R.referenceIndex (time t)) ∧
      p.retains ∧ (∀ i, (proj.ordinary i).val = i.val) ∧
      (∀ x, proj.project (I.inputAt HW.endpoint V.earlier x) = p.project x) ∧
      (∃ w : Fin I.n, w.val = J.n ∧ V.earlier.ReverseList w depth γ) ∧
      (∀ x ∈ HW.endpoint.field.core.realDomain, V.atStart x R.augmented.transverseIndex =
        R.widthPower (V.atStart x) * lateralSign q.sign) ∧
      (∀ i, p.project (BW.point i) = R.hit (time i)) ∧
      ∀ pw, powers.availableSource ≤ pw →
        RoomIn BW.point (R.ambientReferenceTransverse ∘ I.indexAt HW.endpoint V.earlier) pw
          (frozenSlice (fun j => V.oldFree (fr j)) BW.point) (YW 0).core.realDomain ∧
        RoomIn BW.point (R.ambientReferenceTransverse ∘ I.indexAt HW.endpoint V.earlier) pw
          (frozenSlice (fun j => V.oldFree (fr j)) BW.point) (p.project ⁻¹' J.field.core.realDomain) := by
  obtain ⟨TW, mW, kW, nW, dW, FW, bW, YW, BW, HW, V, time, extra, p, proj, retain,
    clock, reorder, stored, len, stores, changes, valid, strict, idx, hp, lower, inp,
    ⟨w, hw, rev⟩, equation, aligned⟩ := R.lift_open_promotion calculus mode depth γ nonneg
  have kept := V.keeps_opening (J := J) R.mode depth (I.d + 1) (I.d + 1 + (cnt + I.n)) extra []
    (fun c hc => (stores c hc).isStore) reorder changes
  let frozen (j : Fin kF) := V.oldFree (fr j)
  have same (j : Fin kF) : (frozen j).val = (C.retention.free (Fin.cast R.center.2.1 (fr j))).val := by
    have e := R.free_inputs (Fin.cast R.center.2.1 (fr j))
    simp only [Fin.cast_cast, Fin.cast_eq_self] at e
    simp only [frozen, Segment.oldFree, Fin.val_cast, retain]
    exact e
  obtain ⟨s, B', H', S, hs, _, ch, idxS, inpS, _, points, rooms⟩ :=
    p.place_selected_sel L moderate.1.1 room.room (R.reference_scale calculus).1
      R.augmented.2.2.2.1 V.earlier kept time strict.tendsto_atTop aligned frozen same
  let p' : CommonInputs J H'.endpoint R.mode.fresh := ⟨p.ordinary, p.count, p.base, p.free⟩
  have index : I.indexAt H'.endpoint (V.extend S).earlier = R.referenceIndex ∘ time ∘ s := by
    rw [Endpoint.indexAt_trans V.earlier S.earlier, idxS, show
      I.indexAt HW.endpoint V.earlier = R.referenceIndex ∘ time from funext idx]
    rfl
  refine ⟨HW.endpoint.Tag, HW.endpoint.m, HW.endpoint.k, HW.endpoint.n, HW.endpoint.d,
    HW.endpoint.F, HW.endpoint.b, HW.endpoint.slots, B', H', V.extend S, time ∘ s, extra, p', proj,
    retain, clock, reorder, stored.extend S, len, stores, ?_, ?_, strict.comp hs, congrFun index,
    hp, lower, ?_, ⟨w, hw, rev.extend S.earlier⟩, ?_, points, ?_⟩
  · rw [Segment.extend_changes, changes, ch, Change.cast_select_adjust]
  · refine V.extend_valid S valid fun i c hc => ?_
    have mem := List.mem_of_getElem? hc
    rw [ch] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> trivial
  · intro x
    rw [Endpoint.inputAt_trans V.earlier S.earlier, inpS]
    exact inp x
  · intro x hx
    rw [Segment.atStart, Endpoint.inputAt_trans V.earlier S.earlier, inpS]
    exact equation x hx
  · intro pw hpw
    have result := rooms pw hpw
    rw [R.selected_scale (V.extend S).earlier (time := time ∘ s) (congrFun index)]
    exact result

end LiftRequest

#print axioms frozenSlice_subset_comp
#print axioms RoomIn.slice_mono
#print axioms CommonInputs.placedHit_rooms_sel
#print axioms CommonInputs.place_selected_sel
#print axioms LiftRequest.promotion_placed_sel

end Hilbert16.CleanRoom
