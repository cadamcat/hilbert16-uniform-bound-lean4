import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Tools.CoalescedReferenceClock
import Hilbert16.CleanRoom.Tools.ReferenceFreeRoom
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # Power room and exact anchors of selected field copies

The fields and the room are unchanged in a copy on a selected
reference sequence. The whole suffix input equality retains exact
anchor alignment under the same chronological copies.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E D' E' : Endpoint source} {r s : ℕ → ℕ}

/-- The selected stage reads its old anchors on the selected clock. -/
theorem SelectedFields.anchor_points (sel : D.SelectedFields D' r) :
    HEq D'.anchors.point (D.anchors.point ∘ r) := by
  obtain ⟨B,H,rfl,_,points,_⟩ := sel
  exact heq_of_eq points

/-- The original real domain and the selected power balls are
literal copies on the further cofinal clock. -/
theorem SelectedFields.room {f : ℕ} (sel : E.SelectedFields E' s) (hs : StrictMono s)
    {frozen : Fin f → Fin E.k} {frozen' : Fin f → Fin E'.k} (free : HEq frozen' frozen)
    {ρ : ℕ → ℝ} {pw : ℕ}
    (room : RoomIn E.anchors.point ρ pw (frozenSlice frozen E.anchors.point) E.field.core.realDomain) :
    RoomIn E'.anchors.point (ρ ∘ s) pw (frozenSlice frozen' E'.anchors.point) E'.field.core.realDomain := by
  obtain ⟨B,H,rfl,_,points,_⟩ := sel
  obtain rfl := eq_of_heq free
  rw [show H.endpoint.anchors.point = E.anchors.point ∘ s from points]
  exact room.reindex hs.tendsto_atTop

/-- The root clock and the input maps identify the whole earlier
reference at the selected completed hits. -/
theorem SelectedFields.anchors_kept (beforeCopy : D.SelectedFields D' r) (suffix : E.SelectedFields E' s)
    (hs : StrictMono s) (old : D.Earlier E) (new : D'.Earlier E')
    (map : HEq (D'.inputAt E' new) (D.inputAt E old)) (kept : D.AnchorsKept E old) :
    D'.AnchorsKept E' new := by
  have clock : r ∘ D'.indexAt E' new = D.indexAt E old ∘ s := by
    funext a
    apply D.history.strict.injective
    have before := congrFun new.index_eq a
    have after := congrFun old.index_eq (s a)
    rw [beforeCopy.root_times,suffix.root_times] at before
    exact before.symm.trans after
  obtain ⟨B,H,rfl,_,earlyPoints,_⟩ := beforeCopy
  obtain ⟨C,K,rfl,_,latePoints,_⟩ := suffix
  have input := eq_of_heq map
  filter_upwards [hs.tendsto_atTop.eventually kept] with a ha
  change H.endpoint.inputAt K.endpoint new (C.point a) = B.point (H.endpoint.indexAt K.endpoint new a)
  rw [input,latePoints,earlyPoints,Function.comp_apply,Function.comp_apply]
  have tick : r (H.endpoint.indexAt K.endpoint new a) = D.indexAt E old (s a) := congrFun clock a
  rw [tick]
  exact ha

/-- Equality of order-embedded free positions also gives equality
of the underlying coordinate functions. -/
theorem freeMap_heq {a a' b b' : ℕ} (ha : a=a') (hb : b=b')
    {f : Fin a ↪o Fin b} {g : Fin a' ↪o Fin b'} (same : HEq f g) :
    HEq (f : Fin a → Fin b) (g : Fin a' → Fin b') := by
  subst a'; subst b'
  obtain rfl := eq_of_heq same
  rfl

/-- The power room of the completed reference clock passes to an
initial selected copy of the exact pulled anchors. -/
theorem SelectedFields.reference_room {f f' : ℕ} (hf : f=f') (h : D.Earlier E) (sel : D.SelectedFields D' (D.indexAt E h ∘ s))
    (hs : StrictMono s) {frozen : Fin f → Fin E.k} {frozen' : Fin f' → Fin D'.k}
    (same : HEq frozen' frozen) (kept : D.AnchorsKept E h)
    {ρ : ℕ → ℝ} {pw : ℕ} (unit : ∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1)
    (room : RoomIn E.anchors.point ρ pw (frozenSlice frozen E.anchors.point) E.field.core.realDomain) :
    RoomIn D'.anchors.point (ρ ∘ s) pw (frozenSlice frozen' D'.anchors.point) D'.field.core.realDomain := by
  subst f'
  obtain ⟨hk,initial⟩ := h.reference_free_room frozen ρ pw unit room
  have equal : ∀ᶠ i in atTop,
      (D.anchors.point ∘ D.indexAt E h) i = (D.inputAt E h ∘ E.anchors.point) i :=
    kept.mono fun _ eq => eq.symm
  have ready := initial.congr_frozen equal
  obtain ⟨B,H,rfl,_,points,_⟩ := sel
  have cast_free {a b d : ℕ} (eq : a=b) {p : Fin d → Fin a} {q : Fin d → Fin b}
      (same : HEq p q) : p = fun j => Fin.cast eq.symm (q j) := by
    subst b
    funext j
    simpa only [Fin.cast_refl,id_eq] using congrFun (eq_of_heq same) j
  have free : frozen' = (fun j => Fin.cast hk.symm (frozen j)) := cast_free hk same
  rw [show H.endpoint.anchors.point = D.anchors.point ∘ (D.indexAt E h ∘ s) from points,free]
  exact ready.reindex hs.tendsto_atTop

#print axioms SelectedFields.anchor_points
#print axioms SelectedFields.room
#print axioms SelectedFields.anchors_kept
#print axioms SelectedFields.reference_room

end Hilbert16.CleanRoom.Endpoint
