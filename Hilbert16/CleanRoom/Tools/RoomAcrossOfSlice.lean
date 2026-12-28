import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.RoomAcross
/-! # The layout room from a slice in the chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source} {C : Segment X I E}
  {L : Layout C e r}

/-- The slice room of the chart gives the same room in layout coordinates. -/
theorem roomAcross_of_roomIn (hits : C.Hits) {kF : ℕ} {fr : Fin kF → Fin X.k} {ρ : ℕ → ℝ} {π : ℕ}
    (room : RoomIn E.anchors.point ρ π (frozenSlice (fun j => C.oldFree (fr j)) E.anchors.point)
      E.field.core.realDomain) (pos : ∀ᶠ a in atTop, 0 < ρ a) :
    L.RoomAcross fr ρ π := by
  obtain ⟨c, hc, near⟩ := room
  refine ⟨c, hc, ?_⟩
  filter_upwards [near, pos] with a ha hρ g held free z hz
  apply ha
  have coord (j : Fin X.k) : L.assembleAt g z (Fin.natAdd E.n (C.oldFree j)) = g j := by
    rw [← L.old]
    simp only [assembleAt, Equiv.symm_apply_apply, Fin.append_right]
  refine ⟨mem_ball.mpr ?_, fun j => ?_⟩
  · rw [dist_pi_lt_iff (mul_pos hc (pow_pos hρ _))]
    intro l
    obtain ⟨i, rfl⟩ := L.perm.surjective l
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [assembleAt, Equiv.symm_apply_apply, Fin.append_left]
      exact (dist_le_pi_dist z (L.anchor a) j).trans_lt (mem_ball.mp hz)
    · rw [L.old, coord, L.anchor_oldFree hits]
      exact free j
  · rw [coord, L.anchor_oldFree hits, held j]

#print axioms roomAcross_of_roomIn

end Hilbert16.CleanRoom.Layout
