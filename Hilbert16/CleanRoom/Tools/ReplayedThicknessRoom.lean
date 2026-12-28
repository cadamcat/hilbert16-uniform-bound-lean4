import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.TrackedRoom
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Tools.ZeroSectionAdmitted
import Hilbert16.CleanRoom.WidthScale
/-! # Room and floor comparison of the exact width on the replay

The exact width of a chart which replays the active block, with its
corrections, takes at its anchors the values of the given width at the
kept anchors of the admitted chart. It therefore keeps the power room
about its own anchors and the logarithmic comparison with the floor, on
the index map of the replay.
Source: `05-elimination.tex:84–98,302–318,495–506,870–877`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Logarithmic comparisons do not see values that agree eventually. -/
theorem ComparableLogs.congr_left {f f' δ : ℕ → ℝ} (h : ComparableLogs f δ)
    (same : ∀ᶠ a in atTop, f' a = f a) : ComparableLogs f' δ := by
  obtain ⟨c,K,hc,hK,ev⟩ := h
  refine ⟨c,K,hc,hK,?_⟩
  filter_upwards [ev,same] with a ha hs
  rw [hs]
  exact ha

/-- The exact width on the replay takes the values of the given width at the
kept anchors. -/
theorem Segment.width_at_kept {X J K : Endpoint source} (G : Segment X J K)
    (kept : J.AnchorsKept K G.earlier) (w : StageWidth J) (v : StageWidth K)
    (read : EqOn (v.current K) (w.current J ∘ G.atStart) K.field.core.realDomain) :
    ∀ᶠ a in atTop, (v.current K ∘ K.anchors.point) a =
      ((w.current J ∘ J.anchors.point) ∘ J.indexAt K G.earlier) a := by
  filter_upwards [kept] with a ha
  change v.current K (K.anchors.point a) = w.current J (J.anchors.point (J.indexAt K G.earlier a))
  rw [read (K.anchors.admissible a),Function.comp_apply]
  change w.current J (J.inputAt K G.earlier (K.anchors.point a)) = _
  rw [ha]

/-- The exact width on a chart which replays a block of operations keeping
rooms and of corrections keeps the power room of the given width about its
own anchors. -/
theorem Segment.replayed_room {X J K W W' : Endpoint source} (G : Segment X J K)
    {p : Retention W J} {out : Retention W' K} {is js : List Instruction} (trace : p.Trace out is js)
    (allowed : ∀ i ∈ is, i.KeepsRoom ∨ i = .adjust) (kept : J.AnchorsKept K G.earlier)
    (w : StageWidth J) (reg : w.Regular J) (v : StageWidth K)
    (read : EqOn (v.current K) (w.current J ∘ G.atStart) K.field.core.realDomain)
    {k₀ : ℕ} (free : Fin k₀ → Fin J.k) {pw : ℕ}
    (room : RoomIn J.anchors.point (w.current J ∘ J.anchors.point) pw (frozenSlice free J.anchors.point)
      J.field.core.realDomain) :
    ∃ free' : Fin k₀ → Fin K.k, (∀ j, (free' j).val = (free j).val) ∧
      RoomIn K.anchors.point (v.current K ∘ K.anchors.point) pw (frozenSlice free' K.anchors.point)
        K.field.core.realDomain := by
  obtain ⟨hk,_⟩ := Endpoint.inputAt_free G.earlier
  let free' : Fin k₀ → Fin K.k := fun j => Fin.cast hk (free j)
  have unit : ∀ᶠ a in atTop, 0 ≤ (w.current J ∘ J.anchors.point) a ∧ (w.current J ∘ J.anchors.point) a ≤ 1 :=
    (reg.vanishes.1.and (reg.vanishes.2.eventually (ge_mem_nhds one_pos))).mono fun _ h => ⟨h.1.le,h.2⟩
  have moved := trace.room_kept (trace.keepsRoomOrAdjust allowed) G.earlier kept free free' (fun _ => rfl)
    room unit
  exact ⟨free',fun _ => rfl,moved.congr_radius (G.width_at_kept kept w v read)⟩

/-- The exact width on the replay keeps the logarithmic comparison of the
given width with the floor, on the index map of the replay. -/
theorem Segment.replayed_comparable {X J K : Endpoint source} (G : Segment X J K)
    (kept : J.AnchorsKept K G.earlier) (w : StageWidth J) (v : StageWidth K)
    (read : EqOn (v.current K) (w.current J ∘ G.atStart) K.field.core.realDomain) {σ : ℕ → ℝ}
    (comparable : ComparableLogs (w.current J ∘ J.anchors.point) σ) :
    ComparableLogs (v.current K ∘ K.anchors.point) (σ ∘ J.indexAt K G.earlier) :=
  (comparable.comp_tendsto (Endpoint.indexAt_strictMono G.earlier).tendsto_atTop).congr_left
    (G.width_at_kept kept w v read)

#print axioms ComparableLogs.congr_left
#print axioms Segment.width_at_kept
#print axioms Segment.replayed_room
#print axioms Segment.replayed_comparable

end Hilbert16.CleanRoom
