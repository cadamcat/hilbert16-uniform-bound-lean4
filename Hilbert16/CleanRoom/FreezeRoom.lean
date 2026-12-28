import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreezeClose
import Hilbert16.CleanRoom.FrozenSegment
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # Frozen balls in a room

Freezing the original free variables at the anchor's values moves a
point no further from the anchor and lands in the frozen points. So the
frozen image of a whole power ball lies in any room that contains the
frozen cut balls. Source: `05-elimination.tex:96–98,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} (C : Segment X I E)

theorem freeze_mem_frozen (W : Endpoint source) (a : ℕ) (x : Space (W.n + W.k)) :
    C.freeze W a x ∈ C.frozen W a :=
  C.freeze_freeze W a x

/-- The frozen image of a power ball lies in a room containing the frozen
cut balls. -/
theorem freeze_ball_room (W : Endpoint source) {ρ : ℕ → ℝ} {power : ℕ}
    {U : ℕ → Set (Space (W.n + W.k))}
    (room : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, region W.anchors.point ρ power (C.frozen W) c i ⊆ U i) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ i in atTop, ∀ x ∈ ball (W.anchors.point i) (c₀ * ρ i ^ power),
      C.freeze W i x ∈ U i := by
  obtain ⟨c, hc, ev⟩ := room
  refine ⟨c, hc, ev.mono fun i hi x hx => hi ⟨?_, C.freeze_mem_frozen W i x⟩⟩
  exact lt_of_le_of_lt (C.dist_freeze_le W i x) hx

#print axioms freeze_mem_frozen
#print axioms freeze_ball_room

end Hilbert16.CleanRoom.Segment
