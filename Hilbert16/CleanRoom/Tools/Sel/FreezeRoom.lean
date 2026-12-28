import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreezeRoom
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.FrozenSegment
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # Frozen balls in a room, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:96–98,495–506`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Metric

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} (C : Segment X I E)

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem freeze_mem_frozen_sel (W : Endpoint source) (a : ℕ) (x : Space (W.n + W.k)) :
    C.freezeSel fr W a x ∈ C.frozenSel fr W a :=
  C.freeze_freeze_sel W a x

/-- The frozen image of a power ball lies in a room containing the frozen
cut balls. -/

theorem freeze_ball_room_sel (W : Endpoint source) {ρ : ℕ → ℝ} {power : ℕ}
    {U : ℕ → Set (Space (W.n + W.k))}
    (room : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, region W.anchors.point ρ power (C.frozenSel fr W) c i ⊆ U i) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ i in atTop, ∀ x ∈ ball (W.anchors.point i) (c₀ * ρ i ^ power),
      C.freezeSel fr W i x ∈ U i := by
  obtain ⟨c, hc, ev⟩ := room
  refine ⟨c, hc, ev.mono fun i hi x hx => hi ⟨?_, C.freeze_mem_frozen_sel W i x⟩⟩
  exact lt_of_le_of_lt (C.dist_freeze_le_sel W i x) hx

end Hilbert16.CleanRoom.Segment

#print axioms Hilbert16.CleanRoom.Segment.freeze_mem_frozen_sel
#print axioms Hilbert16.CleanRoom.Segment.freeze_ball_room_sel
