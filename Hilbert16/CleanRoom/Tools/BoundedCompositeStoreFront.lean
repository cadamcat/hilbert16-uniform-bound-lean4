import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreExtend
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Tools.RealizationWidthStore
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # A member which first stores the unit of its width

When the unit of the width of a realization is not a name, a member first
stores it on the realization and then replays the block on the stored chart.
Read from the realization this is one segment: the store, then the replay,
with the retention of the realization. The store reads every input of the
stored chart as it is, and the stored realization keeps every position of
the realization, so the inputs, the clock, the admitted maps and the old
scalar names of this segment are those of the replay.
Source: `05-elimination.tex:598–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Segment

/-- A plain segment followed by a segment from its end, read from the start of
the plain segment with a given retention of that start. -/
def afterPlain {X J₁ J₂ E : Endpoint source} (S : Segment J₁ J₁ J₂) (G : Segment X J₂ E)
    (r : Retention X J₁) (c : ℕ → ℕ) (init : r.Starts c) : Segment X J₁ E where
  retention := r
  clock := c
  initial := init
  earlier := S.earlier.trans G.earlier
  sameFlag := S.sameFlag.trans G.sameFlag
  sameFree := S.sameFree.trans G.sameFree
  changes := S.changes ++ G.changes.map (Change.cast S.sameFlag.symm S.sameFree.symm)
  expands := by
    rw [List.flatMap_append, ← List.append_assoc, S.expands, Change.flatMap_cast]
    exact G.expands

theorem afterPlain_changes {X J₁ J₂ E : Endpoint source} (S : Segment J₁ J₁ J₂) (G : Segment X J₂ E)
    (r : Retention X J₁) (c : ℕ → ℕ) (init : r.Starts c) :
    (S.afterPlain G r c init).changes = S.changes ++ G.changes.map (Change.cast S.sameFlag.symm S.sameFree.symm) :=
  rfl

theorem afterPlain_atStart {X J₁ J₂ E : Endpoint source} (S : Segment J₁ J₁ J₂) (G : Segment X J₂ E)
    (r : Retention X J₁) (c : ℕ → ℕ) (init : r.Starts c) :
    (S.afterPlain G r c init).atStart = S.atStart ∘ G.atStart :=
  Endpoint.inputAt_trans S.earlier G.earlier

end Segment

section Store

variable {X K : Endpoint source} {J₁ : Endpoint source} (f : PacketFormula (J₁.d+1) J₁.n J₁.m J₁.k)
  (admW : Stage.wellFormed J₁.slots J₁.anchors f) (ok : (J₁.history.packet f).isSome)
  (pos : ((J₁.history.packet f).get ok).Positive) (can : Stage.canStore J₁.slots J₁.anchors f ok)

/-- The store of a formula on a chart, followed by a segment from the stored
chart, read from the chart with a given retention. -/
def Segment.storeThen (G : Segment X (Retention.rightStored f admW ok pos can) K) (r : Retention X J₁)
    (c : ℕ → ℕ) (init : r.Starts c) : Segment X J₁ K :=
  (J₁.history.storeSegment f admW ok pos can).afterPlain G r c init

/-- The store reads the anchors on the clock of the store. -/
theorem storeSegment_indexAt :
    J₁.indexAt (Retention.rightStored f admW ok pos can) (J₁.history.storeSegment f admW ok pos can).earlier =
      Retention.storeClock f ok can := by
  funext a
  have e := congrFun (J₁.history.storeSegment_index f admW ok pos can) a
  change (J₁.history.storeSegment f admW ok pos can).clock (J₁.indexAt _ _ a) = _ at e
  rw [(J₁.history.storeSegment_plain f admW ok pos can).2] at e
  exact e

variable (G : Segment X (Retention.rightStored f admW ok pos can) K) (r : Retention X J₁) (c : ℕ → ℕ)
  (init : r.Starts c)

/-- The inputs read at the start are those of the segment after the store. -/
theorem Segment.storeThen_atStart :
    (Segment.storeThen f admW ok pos can G r c init).atStart = G.atStart := by
  have hS : (J₁.history.storeSegment f admW ok pos can).atStart = id :=
    (J₁.history.storeSegment_plain f admW ok pos can).input.symm.trans
      (J₁.history.storeSegment_input f admW ok pos can)
  funext x
  have e := congrFun (Segment.afterPlain_atStart (J₁.history.storeSegment f admW ok pos can) G r c init) x
  exact e.trans (congrFun hS (G.atStart x))

/-- The clock of the start, read after the store, is the clock of the segment
after the store. -/
theorem Segment.storeThen_index (hc : c ∘ Retention.storeClock f ok can = G.clock) :
    (Segment.storeThen f admW ok pos can G r c init).index = G.index := by
  funext a
  have e := congrFun (Endpoint.indexAt_trans (J₁.history.storeSegment f admW ok pos can).earlier G.earlier) a
  have s := congrFun (storeSegment_indexAt f admW ok pos can)
    ((Retention.rightStored f admW ok pos can).indexAt K G.earlier a)
  calc c (J₁.indexAt K ((J₁.history.storeSegment f admW ok pos can).earlier.trans G.earlier) a)
      = c (J₁.indexAt (Retention.rightStored f admW ok pos can) (J₁.history.storeSegment f admW ok pos can).earlier
          ((Retention.rightStored f admW ok pos can).indexAt K G.earlier a)) := congrArg c e
    _ = c (Retention.storeClock f ok can ((Retention.rightStored f admW ok pos can).indexAt K G.earlier a)) :=
          congrArg c s
    _ = G.clock ((Retention.rightStored f admW ok pos can).indexAt K G.earlier a) := congrFun hc _

/-- The changes are the store and then the changes after it. -/
theorem Segment.storeThen_changes :
    (Segment.storeThen f admW ok pos can G r c init).changes =
      .store f :: G.changes.map (Change.cast (J₁.history.storeSegment f admW ok pos can).sameFlag.symm
        (J₁.history.storeSegment f admW ok pos can).sameFree.symm) :=
  rfl

/-- A member whose unit is not a name and which first stores it has a width
front of one store. -/
theorem Segment.storeThen_widthFront (w : StageWidth J₁) (hf : f = w.unit) (unnamed : ∀ i, w.unit ≠ .base i) :
    (Segment.storeThen f admW ok pos can G r c init).WidthFront w 1 := by
  subst hf
  exact Or.inr ⟨rfl, unnamed, _, rfl, rfl⟩

variable {J I' : Endpoint source} {p : Retention J J₁}

/-- The stored realization projects as the realization. -/
theorem storeRight_project (z : Space ((Retention.rightStored f admW ok pos can).n +
    (Retention.rightStored f admW ok pos can).k)) :
    (p.storeRight f admW ok pos can).project z = p.project z :=
  rfl

/-- The stored realization keeps the values of the old scalar names. -/
theorem storeRight_slot_val (x : Fin (J.d+1)) : ((p.storeRight f admW ok pos can).slot x).val = (p.slot x).val :=
  rfl

/-- The admitted maps of the replay after the store are those of the segment
read from the realization. -/
theorem Segment.storeThen_maps (R₂ : Segment X J I') {out : Retention I' K}
    (maps : out.AlongFree fun z => (p.storeRight f admW ok pos can).project
      ((Retention.rightStored f admW ok pos can).inputAt K G.earlier z) = J.inputAt I' R₂.earlier (out.project z)) :
    out.AlongFree fun z => p.project (J₁.inputAt K (Segment.storeThen f admW ok pos can G r c init).earlier z) =
      J.inputAt I' R₂.earlier (out.project z) := by
  have read : ∀ z, J₁.inputAt K (Segment.storeThen f admW ok pos can G r c init).earlier z =
      (Retention.rightStored f admW ok pos can).inputAt K G.earlier z :=
    fun z => congrFun (Segment.storeThen_atStart f admW ok pos can G r c init) z
  intro W
  filter_upwards [maps W] with a near admitted
  filter_upwards [near admitted] with x hx
  rw [read]
  exact hx

/-- A comparison with the insertion of the stored realization has the
insertion of the realization. -/
theorem storeRight_sameInsertion {out : Retention I' K} (h : out.sameInsertion (p.storeRight f admW ok pos can)) :
    out.sameInsertion p :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The old scalar names of a comparison read through the stored realization
are read through the realization. -/
theorem storeRight_slots {out : Retention I' K}
    (h : ∀ x : Fin (J.d+1), ∃ y : Fin (I'.d+1), y.val = x.val ∧
      (out.slot y).val = ((p.storeRight f admW ok pos can).slot x).val) :
    ∀ x : Fin (J.d+1), ∃ y : Fin (I'.d+1), y.val = x.val ∧ (out.slot y).val = (p.slot x).val :=
  h

end Store

#print axioms Segment.afterPlain_atStart
#print axioms storeSegment_indexAt
#print axioms Segment.storeThen_atStart
#print axioms Segment.storeThen_index
#print axioms Segment.storeThen_changes
#print axioms Segment.storeThen_widthFront
#print axioms storeRight_project
#print axioms storeRight_slot_val
#print axioms Segment.storeThen_maps
#print axioms storeRight_sameInsertion
#print axioms storeRight_slots

end Hilbert16.CleanRoom
