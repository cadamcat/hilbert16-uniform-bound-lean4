import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StableAdjustment
import Hilbert16.CleanRoom.Tools.CompositePointRecords
import Hilbert16.CleanRoom.Tools.CompositeRecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.RoomAcross
/-! # The room across the added free scales of a member read through a chain

A member read through a chain after a smaller member on the same final chart
has the room across its added free scales when the smaller member has it at
the same scale: a value of the old free inputs of the member in its box, with a
point of its ball, reads back to a value of the old free inputs of the smaller
member in its box, with a point of its ball, at the same point of the final
chart; the original free inputs stay at the anchor.
Source: `05-elimination.tex:84–98,498–499,636–653,807–813`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

variable {X J₁ D K E : Endpoint source} {V : Segment X J₁ E} {S : Segment D K E} {e r r' : ℕ}

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A member on the final chart of a smaller member has the room across its
added free scales, with the same power, when the smaller member has it at the
same scale. -/
theorem Layout.composite_roomAcrossAdded (M : Layout V e r) (L' : Layout S e r') (hitsV : V.Hits)
    (hitsS : S.Hits) {ρ ρ' : ℕ → ℝ} (same : ∀ᶠ a in atTop, ρ' a = ρ a) {π : ℕ}
    (lower : L'.RoomAcrossAdded ρ' π) : M.RoomAcrossAdded ρ π := by
  obtain ⟨c, hc, ev⟩ := lower
  refine ⟨c, hc, ?_⟩
  filter_upwards [ev, same] with a ha hs g hroot hbox z hz
  have hR : 0 < c * ρ a ^ π := dist_nonneg.trans_lt (mem_ball.mp hz)
  have near := M.assembleAt_near hitsV a hR (mem_ball.mp hz) hbox
  rw [← hs] at near
  have smaller := ha (fun j => M.assembleAt g z (Fin.natAdd E.n (S.oldFree j)))
    (fun j₀ => ?_) (fun j' => ?_) (fun p => M.assembleAt g z (L'.perm (Fin.castAdd D.k p))) ?_
  · rwa [L'.assembleAt_readBack] at smaller
  · -- the original free inputs stay at the anchor
    change M.assembleAt g z (Fin.natAdd E.n (S.oldFree (D.oldFree j₀))) = L'.frozenValue a (D.oldFree j₀)
    rw [L'.frozenValue_at_hits hitsS, S.retained_original, ← V.retained_original, ← M.old]
    simp only [Layout.assembleAt, Equiv.symm_apply_apply, Fin.append_right]
    rw [hroot j₀, M.frozenValue_at_hits hitsV, M.old]
  · change dist (M.assembleAt g z (Fin.natAdd E.n (S.oldFree j'))) (L'.frozenValue a j') < c * ρ' a ^ π
    rw [L'.frozenValue_at_hits hitsS]
    exact (dist_le_pi_dist _ _ _).trans_lt near
  · refine mem_ball.mpr ((dist_pi_lt_iff (dist_nonneg.trans_lt near)).mpr fun p => ?_)
    exact (dist_le_pi_dist (M.assembleAt g z) (E.anchors.point a) _).trans_lt near

#print axioms Layout.composite_roomAcrossAdded

end Hilbert16.CleanRoom
