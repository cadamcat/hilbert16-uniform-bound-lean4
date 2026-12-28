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
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.BlockRoom
import Hilbert16.CleanRoom.Tools.BoundedCompositeFreeAnchors
import Hilbert16.CleanRoom.Tools.CompositeFreeAnchors
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.StartRoomTransport
/-! # The start room of the bounded composite start

When the lift adds no free input, the composite start retains the free inputs
of the active chart exactly where the start of the smaller block retains those
of its chart, and its anchors hold the free inputs of the anchors of that start
at the clock of the replay. Its start room along the clock of the composite
block is then the start room of the smaller block, read on the inherited floor
along the clock of the prefix.
Source: `04-calculus.tex:1121–1125`, `05-elimination.tex:793–816,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- An order embedding between equal counts is the identity. -/
theorem embedding_val_of_card {a c : ℕ} (h : a = c) (f : Fin a ↪o Fin c) (i : Fin a) :
    (f i).val = i.val := by
  subst h
  have surj : Function.Surjective f := Finite.surjective_of_injective f.injective
  have e : (f : Fin a → Fin a) = id :=
    (f.strictMono.range_inj_of_wellFoundedLT strictMono_id).1 (by rw [surj.range_eq, Set.range_id])
  rw [congrFun e i]
  rfl

/-- When the lift adds no free input, the composite start retains each free
input of the active chart where the start of the smaller block retains it. -/
theorem bounded_composite_free_same {X W' U' D I' V' X' J : Endpoint source}
    (C : Segment X X W') (VV : Segment W' U' D) (noAdd : W'.k = U'.k) (B : Segment D I' V')
    (later₁ : X'.Earlier U') {q₁ : Retention X X'} (later₂ : J.Earlier I') {q₂ : Retention X' J}
    (ins₂ : B.retention.sameInsertion q₂) (hXK : X.k = D.k) (j : Fin D.k) :
    (((C.retention.compose q₁).compose q₂).free (Fin.cast hXK.symm j)).val = (B.retention.free j).val := by
  have hX : X.k = X'.k := C.earlier.counts.2.trans (noAdd.trans later₁.counts.2.symm)
  have hD : X'.k = D.k := (later₁.trans VV.earlier).counts.2
  have hJ : J.k = I'.k := later₂.counts.2
  change (q₂.free (q₁.free (C.retention.free (Fin.cast hXK.symm j)))).val = _
  have hi : (C.retention.free (Fin.cast hXK.symm j)).val = j.val :=
    (embedding_val_of_card rfl _ _).trans (by simp)
  have h₁ : (q₁.free (C.retention.free (Fin.cast hXK.symm j))).val = j.val :=
    (embedding_val_of_card hX _ _).trans hi
  have h₂ := embedding_val_of_heq hD hJ ins₂.2.1 (q₁.free (C.retention.free (Fin.cast hXK.symm j)))
  have e : Fin.cast hD (q₁.free (C.retention.free (Fin.cast hXK.symm j))) = j := Fin.ext (by simp [h₁])
  rw [← h₂, e]

/-- When the lift adds no free input and the active chart keeps the free
domain of the chart of the smaller family, the composite start has the start
room of the start of the smaller block along the clock mapped to it. -/
theorem bounded_composite_start_room {X W' U' D I' V' X' J : Endpoint source}
    (C : Segment X X W') (VV : Segment W' U' D) (noAdd : W'.k = U'.k) (keep : X.KeepsFreeDomain D)
    (B : Segment D I' V') (later₁ : X'.Earlier U') {q₁ : Retention X X'} (later₂ : J.Earlier I')
    {q₂ : Retention X' J} (ins₂ : B.retention.sameInsertion q₂)
    (freeAnchors : ∀ᶠ b in atTop, ∀ (j : Fin J.k) (j' : Fin I'.k), j'.val = j.val →
      J.anchors.point (J.indexAt I' later₂ b) (Fin.natAdd J.n j) = I'.anchors.point b (Fin.natAdd I'.n j'))
    {clock κ : ℕ → ℕ} (hc : StrictMono clock) (hκ : κ = J.indexAt I' later₂ ∘ clock)
    {σ σ' : ℕ → ℝ} (nonneg : ∀ a, 0 ≤ σ a) (le : ∀ᶠ a in atTop, σ a ≤ σ' a)
    (le1 : ∀ᶠ a in atTop, σ' a ≤ 1) (lower : B.retention.StartRoomAlong clock σ') :
    ((C.retention.compose q₁).compose q₂).StartRoomAlong κ σ := by
  subst hκ
  have hXK : X.k = D.k := C.earlier.counts.2.trans (noAdd.trans VV.earlier.counts.2)
  have hk : J.k = I'.k := later₂.counts.2
  refine Retention.StartRoomAlong.of_later_block later₂ hk ?_ hXK keep
    (bounded_composite_free_same C VV noAdd B later₁ later₂ ins₂ hXK) B.initial.project_anchors
    B.clock_strict hc nonneg le le1 lower
  filter_upwards [freeAnchors] with b hb j
  exact hb j (Fin.cast hk j) rfl

/-- The composite block retains through the replays of the prefix. -/
theorem bounded_composite_retention {X W' U' D I' V' X' J : Endpoint source}
    (C : Segment X X W') (VV : Segment W' U' D) (B : Segment D I' V') {q₁ : Retention X X'}
    (R₁ : Segment X X' U') (ret₁ : R₁.retention = C.retention.compose q₁) {q₂ : Retention X' J}
    (R₂ : Segment X J I') (ret₂ : R₂.retention = (R₁.extend VV.suffix).retention.compose q₂) :
    (R₂.extend B.suffix).retention = (C.retention.compose q₁).compose q₂ := by
  change R₂.retention = _
  rw [ret₂]
  change R₁.retention.compose q₂ = _
  rw [ret₁]

/-- The clock of the composite block is the clock of the smaller block mapped
to the composite start. -/
theorem bounded_composite_clock {X J I' D V' : Endpoint source} (B : Segment D I' V')
    (R₂ : Segment X J I') (v : ℕ → ℕ) :
    J.indexAt V' (R₂.extend B.suffix).earlier ∘ v = J.indexAt I' R₂.earlier ∘ (I'.indexAt V' B.earlier ∘ v) := by
  rw [show (R₂.extend B.suffix).earlier = R₂.earlier.trans B.earlier from rfl, Endpoint.indexAt_trans]
  rfl

/-- The floor of the active chart along the clock of the composite block is
the inherited floor along the clock of the smaller block. -/
theorem bounded_composite_floor {X W' U' D I' V' J : Endpoint source}
    (C : Segment X X W') (VV : Segment W' U' D) (B : Segment D I' V') (R₂ : Segment X J I')
    (index : ∀ᶠ a in atTop, (R₂.extend B.suffix).index a = C.index (VV.index (B.index a)))
    (δ : NumericalWidth) (hτ : StrictMono (C.index ∘ VV.index)) {v : ℕ → ℕ} (hv : StrictMono v) :
    ∀ᶠ a in atTop,
      δ.value ((R₂.extend B.suffix).clock (J.indexAt V' (R₂.extend B.suffix).earlier (v a))) ≤
        (alongFloor δ (C.index ∘ VV.index) hτ).value (B.clock (I'.indexAt V' B.earlier (v a))) := by
  filter_upwards [hv.tendsto_atTop.eventually index] with a ha
  exact (congrArg δ.value ha).le

/-- The start room of the composite block along its clock, on the floor of the
active chart, from the start room of the smaller block along its clock, on the
inherited floor along the clock of the prefix. -/
theorem bounded_composite_start_room_along {X W' U' D I' V' X' J : Endpoint source}
    (C : Segment X X W') (VV : Segment W' U' D) (noAdd : W'.k = U'.k) (keep : X.KeepsFreeDomain D)
    (B : Segment D I' V') {q₁ : Retention X X'} (R₁ : Segment X X' U')
    (ret₁ : R₁.retention = C.retention.compose q₁) {q₂ : Retention X' J}
    (ins₂ : B.retention.sameInsertion q₂) (R₂ : Segment X J I')
    (ret₂ : R₂.retention = (R₁.extend VV.suffix).retention.compose q₂)
    (freeAnchors : ∀ᶠ b in atTop, ∀ (j : Fin J.k) (j' : Fin I'.k), j'.val = j.val →
      J.anchors.point (J.indexAt I' R₂.earlier b) (Fin.natAdd J.n j) = I'.anchors.point b (Fin.natAdd I'.n j'))
    (index : ∀ᶠ a in atTop, (R₂.extend B.suffix).index a = C.index (VV.index (B.index a)))
    (δ : NumericalWidth) (hτ : StrictMono (C.index ∘ VV.index)) {v : ℕ → ℕ} (hv : StrictMono v)
    (lower : B.retention.StartRoomAlong (I'.indexAt V' B.earlier ∘ v)
      ((alongFloor δ (C.index ∘ VV.index) hτ).value ∘ B.clock ∘ (I'.indexAt V' B.earlier ∘ v))) :
    (R₂.extend B.suffix).retention.StartRoomAlong (J.indexAt V' (R₂.extend B.suffix).earlier ∘ v)
      (δ.value ∘ (R₂.extend B.suffix).clock ∘ (J.indexAt V' (R₂.extend B.suffix).earlier ∘ v)) := by
  rw [bounded_composite_retention C VV B R₁ ret₁ R₂ ret₂]
  exact bounded_composite_start_room C VV noAdd keep B R₁.earlier R₂.earlier ins₂ freeAnchors
    ((Endpoint.indexAt_strictMono B.earlier).comp hv) (bounded_composite_clock B R₂ v)
    (fun a => (δ.positive _).le) (bounded_composite_floor C VV B R₂ index δ hτ hv)
    (Eventually.of_forall fun a => (alongFloor δ (C.index ∘ VV.index) hτ).small _) lower

/-- When the lift adds no free input, the composite start has about its
anchors the power room of the start of the smaller block, read along the clock
mapped to it, on the slice of its own retained free inputs. -/
theorem bounded_composite_room {X W' U' D I' V' X' J : Endpoint source}
    (C : Segment X X W') (VV : Segment W' U' D) (noAdd : W'.k = U'.k)
    (B : Segment D I' V') (later₁ : X'.Earlier U') {q₁ : Retention X X'} (later₂ : J.Earlier I')
    {q₂ : Retention X' J} (ins₂ : B.retention.sameInsertion q₂)
    (freeAnchors : ∀ᶠ b in atTop, ∀ (j : Fin J.k) (j' : Fin I'.k), j'.val = j.val →
      J.anchors.point (J.indexAt I' later₂ b) (Fin.natAdd J.n j) = I'.anchors.point b (Fin.natAdd I'.n j'))
    {clock κ : ℕ → ℕ} (hc : StrictMono clock) (hκ : κ = J.indexAt I' later₂ ∘ clock)
    {ρ ρ' : ℕ → ℝ} (pos : ∀ a, 0 < ρ a) (small : ∀ a, ρ a ≤ 1) (le : ∀ᶠ a in atTop, ρ a ≤ ρ' a) {pw : ℕ}
    (room : RoomIn (I'.anchors.point ∘ clock) ρ' pw (frozenSlice B.retention.free (I'.anchors.point ∘ clock))
      I'.field.core.realDomain) :
    RoomIn (J.anchors.point ∘ κ) ρ pw
      (frozenSlice ((C.retention.compose q₁).compose q₂).free (J.anchors.point ∘ κ)) J.field.core.realDomain := by
  subst hκ
  have hXK : X.k = D.k := C.earlier.counts.2.trans (noAdd.trans VV.earlier.counts.2)
  have hk : J.k = I'.k := later₂.counts.2
  refine Endpoint.Earlier.room_of_later later₂ hk ?_ _ _
    (fun j' => ⟨Fin.cast hXK.symm j', bounded_composite_free_same C VV noAdd B later₁ later₂ ins₂ hXK j'⟩)
    hc pos small le room
  filter_upwards [freeAnchors] with b hb j
  exact hb j (Fin.cast hk j) rfl

/-- The power room of the composite block along its clock, on the floor of
the active chart, from that of the smaller block along its clock, on the
inherited floor along the clock of the prefix. -/
theorem bounded_composite_room_along {X W' U' D I' V' X' J : Endpoint source}
    (C : Segment X X W') (VV : Segment W' U' D) (noAdd : W'.k = U'.k)
    (B : Segment D I' V') {q₁ : Retention X X'} (R₁ : Segment X X' U')
    (ret₁ : R₁.retention = C.retention.compose q₁) {q₂ : Retention X' J}
    (ins₂ : B.retention.sameInsertion q₂) (R₂ : Segment X J I')
    (ret₂ : R₂.retention = (R₁.extend VV.suffix).retention.compose q₂)
    (freeAnchors : ∀ᶠ b in atTop, ∀ (j : Fin J.k) (j' : Fin I'.k), j'.val = j.val →
      J.anchors.point (J.indexAt I' R₂.earlier b) (Fin.natAdd J.n j) = I'.anchors.point b (Fin.natAdd I'.n j'))
    (index : ∀ᶠ a in atTop, (R₂.extend B.suffix).index a = C.index (VV.index (B.index a)))
    (δ : NumericalWidth) (hτ : StrictMono (C.index ∘ VV.index)) {v : ℕ → ℕ} (hv : StrictMono v)
    (lower : ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn (I'.anchors.point ∘ (I'.indexAt V' B.earlier ∘ v))
      ((alongFloor δ (C.index ∘ VV.index) hτ).value ∘ B.clock ∘ (I'.indexAt V' B.earlier ∘ v)) pw
      (frozenSlice B.retention.free (I'.anchors.point ∘ (I'.indexAt V' B.earlier ∘ v))) I'.field.core.realDomain) :
    ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn (J.anchors.point ∘ (J.indexAt V' (R₂.extend B.suffix).earlier ∘ v))
      (δ.value ∘ (R₂.extend B.suffix).clock ∘ (J.indexAt V' (R₂.extend B.suffix).earlier ∘ v)) pw
      (frozenSlice (R₂.extend B.suffix).retention.free
        (J.anchors.point ∘ (J.indexAt V' (R₂.extend B.suffix).earlier ∘ v))) J.field.core.realDomain := by
  obtain ⟨pw, hpw, room⟩ := lower
  refine ⟨pw, hpw, ?_⟩
  rw [bounded_composite_retention C VV B R₁ ret₁ R₂ ret₂]
  exact bounded_composite_room C VV noAdd B R₁.earlier R₂.earlier ins₂ freeAnchors
    ((Endpoint.indexAt_strictMono B.earlier).comp hv) (bounded_composite_clock B R₂ v)
    (fun a => δ.positive _) (fun a => δ.small _) (bounded_composite_floor C VV B R₂ index δ hτ hv) room

#print axioms embedding_val_of_card
#print axioms bounded_composite_free_same
#print axioms bounded_composite_start_room
#print axioms bounded_composite_retention
#print axioms bounded_composite_clock
#print axioms bounded_composite_floor
#print axioms bounded_composite_start_room_along
#print axioms bounded_composite_room
#print axioms bounded_composite_room_along

end Hilbert16.CleanRoom
