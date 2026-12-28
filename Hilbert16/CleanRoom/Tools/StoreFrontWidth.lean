import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Tools.AnchoredChargeCompose
import Hilbert16.CleanRoom.Tools.BoundedCompositeStoreFront
import Hilbert16.CleanRoom.Tools.QuietPreludeWidth
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.SingleThicknessCharges
import Hilbert16.CleanRoom.Tools.StoreFrontReplay
import Hilbert16.CleanRoom.Tools.TrackedRoom
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.Retest.PrefixSupport
/-! # The stored width and the charges of the replay after the store

The width whose unit is the new name of the stored unit of a regular width is
regular and equal to the old width on the stored chart, so it is the old width
on the clock of the store along the anchors. It keeps the room of the old width:
the store keeps the rooms about points tracking the anchors. The added inputs
which a comparison keeps at the stored chart are kept at the chart on the clock
of the store. The store followed by the replay on the stored chart reads the old
width through the replay, and it is charged in the old width at its hits when the
unit is moderate and the replay is charged in the stored width: read from the
chart, the store followed by the replay has the factors of the store and then
those of the replay.
Source: `05-elimination.tex:598–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

section Width

variable {J₁ : Endpoint source} (w : StageWidth J₁) (admW : Stage.wellFormed J₁.slots J₁.anchors w.unit)
  (ok : (J₁.history.packet w.unit).isSome) (pos : ((J₁.history.packet w.unit).get ok).Positive)
  (can : Stage.canStore J₁.slots J₁.anchors w.unit ok)

/-- The width whose unit is the new name of the stored unit. -/
def StageWidth.storedUnit : StageWidth (Retention.rightStored w.unit admW ok pos can) :=
  ⟨w.exponent, w.strict, .base (Fin.last (J₁.d+1))⟩

set_option backward.isDefEq.respectTransparency false in
/-- The stored width is regular. -/
theorem StageWidth.storedUnit_regular (regular : w.Regular J₁) :
    (w.storedUnit admW ok pos can).Regular (Retention.rightStored w.unit admW ok pos can) :=
  (J₁.quiet_store_width_unit_of_paid w regular admW ok pos can).2.2.2.2.2.2.1

set_option backward.isDefEq.respectTransparency false in
/-- The stored width is the old width on the stored chart. -/
theorem StageWidth.storedUnit_eqOn (regular : w.Regular J₁) :
    EqOn ((w.storedUnit admW ok pos can).current (Retention.rightStored w.unit admW ok pos can)) (w.current J₁)
      (Retention.rightStored w.unit admW ok pos can).field.core.realDomain :=
  (J₁.quiet_store_width_unit_of_paid w regular admW ok pos can).2.2.2.2.2.2.2

/-- Along the anchors the stored width is the old width on the clock of the store. -/
theorem StageWidth.storedUnit_along (regular : w.Regular J₁) :
    (w.storedUnit admW ok pos can).current (Retention.rightStored w.unit admW ok pos can) ∘
        (Retention.rightStored w.unit admW ok pos can).anchors.point =
      (w.current J₁ ∘ J₁.anchors.point) ∘ Retention.storeClock w.unit ok can := by
  funext a
  exact w.storedUnit_eqOn admW ok pos can regular
    ((Retention.rightStored w.unit admW ok pos can).anchors.admissible a)

set_option backward.isDefEq.respectTransparency false in
/-- The stored width keeps the room of the old width. -/
theorem StageWidth.hasRoom_storedUnit (regular : w.Regular J₁) {q : ℕ} {free : Fin q → Fin J₁.k}
    (room : w.hasRoom free) : (w.storedUnit admW ok pos can).hasRoom free := by
  obtain ⟨pw, one, roomW⟩ := room
  refine ⟨pw, one, ?_⟩
  have tend := (Retention.storeClock_strict w.unit ok can).tendsto_atTop
  have unit : ∀ᶠ a in atTop, 0 ≤ ((w.current J₁ ∘ J₁.anchors.point) ∘ Retention.storeClock w.unit ok can) a ∧
      ((w.current J₁ ∘ J₁.anchors.point) ∘ Retention.storeClock w.unit ok can) a ≤ 1 := by
    filter_upwards [tend.eventually regular.vanishes.1,
      (regular.vanishes.2.comp tend).eventually (ge_mem_nhds zero_lt_one)] with a h₁ h₂
    exact ⟨h₁.le, h₂⟩
  have moved := roomW.reindex tend
  have stored := J₁.history.roomIn_absorb_along w.unit admW ok pos can
    (Tracks.self tend J₁.anchors.ordinary_converges) moved unit
  exact stored.congr_radius (Eventually.of_forall fun a => congrFun (w.storedUnit_along admW ok pos can regular) a)

end Width

/-- The added inputs kept at the stored chart are kept at the chart on the clock
of the store. -/
theorem Retention.KeepsAddedAt.of_rightStored {J₁ I' K : Endpoint source}
    (f : PacketFormula (J₁.d+1) J₁.n J₁.m J₁.k) (admW : Stage.wellFormed J₁.slots J₁.anchors f)
    (ok : (J₁.history.packet f).isSome) (pos : ((J₁.history.packet f).get ok).Positive)
    (can : Stage.canStore J₁.slots J₁.anchors f ok) {out : Retention I' K} {w' : ℕ → ℕ}
    (h : out.KeepsAddedAt (Retention.rightStored f admW ok pos can) w') :
    out.KeepsAddedAt J₁ (Retention.storeClock f ok can ∘ w') :=
  fun a => h a

section Replay

variable {X K J₁ : Endpoint source} (w : StageWidth J₁) (admW : Stage.wellFormed J₁.slots J₁.anchors w.unit)
  (ok : (J₁.history.packet w.unit).isSome) (pos : ((J₁.history.packet w.unit).get ok).Positive)
  (can : Stage.canStore J₁.slots J₁.anchors w.unit ok)
  (G : Segment X (Retention.rightStored w.unit admW ok pos can) K) (r : Retention X J₁) (c : ℕ → ℕ)
  (init : r.Starts c)

set_option backward.isDefEq.respectTransparency false in
/-- A width read through the replay in the stored width is read through the
store and the replay in the old width. -/
theorem Segment.storeThen_width_reads (regular : w.Regular J₁) {u : StageWidth K}
    (eqU : EqOn (u.current K) ((w.storedUnit admW ok pos can).current (Retention.rightStored w.unit admW ok pos can) ∘
      (Retention.rightStored w.unit admW ok pos can).inputAt K G.earlier) K.field.core.realDomain) :
    EqOn (u.current K) (w.current J₁ ∘ J₁.inputAt K (Segment.storeThen w.unit admW ok pos can G r c init).earlier)
      K.field.core.realDomain := by
  intro x hx
  have e₃ : J₁.inputAt K (Segment.storeThen w.unit admW ok pos can G r c init).earlier x =
      (Retention.rightStored w.unit admW ok pos can).inputAt K G.earlier x :=
    congrFun (Segment.storeThen_atStart w.unit admW ok pos can G r c init) x
  have e₂ := w.storedUnit_eqOn admW ok pos can regular (G.earlier.inside x hx)
  show u.current K x = w.current J₁ (J₁.inputAt K (Segment.storeThen w.unit admW ok pos can G r c init).earlier x)
  rw [e₃, eqU hx]
  exact e₂

set_option backward.isDefEq.respectTransparency false in
/-- The store and the replay are charged in the old width at their hits when the
unit is moderate and the replay is charged in the stored width. -/
theorem Segment.storeThen_charges (regular : w.Regular J₁) (paid : w.moderateUnit J₁)
    (kept : (Retention.rightStored w.unit admW ok pos can).AnchorsKept K G.earlier)
    (charges : G.chargesAtHits ((w.storedUnit admW ok pos can).current (Retention.rightStored w.unit admW ok pos can) ∘
      (Retention.rightStored w.unit admW ok pos can).anchors.point)) :
    (Segment.storeThen w.unit admW ok pos can G r c init).chargesAtHits (w.current J₁ ∘ J₁.anchors.point) := by
  obtain ⟨plain, hits, steps, _, _, _, _, _⟩ := J₁.quiet_store_width_unit_of_paid w regular admW ok pos can
  have front := Segment.width_unit_store_charges (J₁.history.storeSegment w.unit admW ok pos can) w plain hits steps
    paid (w.current J₁ ∘ J₁.anchors.point) (Eventually.of_forall fun _ => rfl)
  have along : (w.current J₁ ∘ J₁.anchors.point) ∘ J₁.indexAt (Retention.rightStored w.unit admW ok pos can)
      (J₁.history.storeSegment w.unit admW ok pos can).earlier =
      (w.storedUnit admW ok pos can).current (Retention.rightStored w.unit admW ok pos can) ∘
        (Retention.rightStored w.unit admW ok pos can).anchors.point := by
    rw [storeSegment_indexAt, w.storedUnit_along admW ok pos can regular]
  have last : G.suffix.chargesAtHits ((w.current J₁ ∘ J₁.anchors.point) ∘
      J₁.indexAt (Retention.rightStored w.unit admW ok pos can) (J₁.history.storeSegment w.unit admW ok pos can).earlier) := by
    rw [along]
    exact charges
  exact Segment.charges_extend_at_hits (J₁.history.storeSegment w.unit admW ok pos can) G.suffix _ kept front last

end Replay

#print axioms StageWidth.storedUnit_regular
#print axioms StageWidth.storedUnit_eqOn
#print axioms StageWidth.storedUnit_along
#print axioms StageWidth.hasRoom_storedUnit
#print axioms Retention.KeepsAddedAt.of_rightStored
#print axioms Segment.storeThen_width_reads
#print axioms Segment.storeThen_charges

end Hilbert16.CleanRoom
