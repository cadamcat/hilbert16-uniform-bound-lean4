import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.RoomNear
/-! # Rooms in a restricted packet

A restricted packet is defined on an ordinary ball about the base with
the free inputs near those of the anchors. Power-sized rooms about the
anchors of the larger packet therefore lie in the restricted one as well.
Source: `05-elimination.tex:319–332`, `04-calculus.tex:561–586`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A room about the anchors in a packet is a room in every restriction. -/
theorem RoomIn.of_restriction {C D : PacketCore T F n b} (R : PacketRestriction C D)
    (A : PacketRegimeWitness C) {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space (n + k))}
    (room : RoomIn A.point ρ power slice C.realDomain)
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    RoomIn A.point ρ power slice D.realDomain := by
  obtain ⟨c, hc, ev⟩ := room
  obtain ⟨r, hr, box⟩ := room_of_restriction R A 1
  have hc' : 0 < min c (min (r / 2) 1) := lt_min hc (lt_min (half_pos hr) one_pos)
  refine ⟨min c (min (r / 2) 1), hc', ?_⟩
  filter_upwards [ev, box, ordinary_near_of_anchor A hr, unit] with i hi hb ho hu z hz
  have hpow : ρ i ^ power ≤ 1 := pow_le_one₀ hu.1 hu.2
  have hpow0 : 0 ≤ ρ i ^ power := pow_nonneg hu.1 _
  have inC : z ∈ C.realDomain := hi (mem_region_of_le hpow0 (min_le_left _ _) hz)
  have hd : dist z (A.point i) < min (r / 2) 1 := by
    have h₀ := Metric.mem_ball.mp hz.1
    calc dist z (A.point i) < min c (min (r / 2) 1) * ρ i ^ power := h₀
      _ ≤ min c (min (r / 2) 1) := mul_le_of_le_one_right hc'.le hpow
      _ ≤ min (r / 2) 1 := min_le_right _ _
  refine hb z inC (ho z (lt_of_lt_of_le hd (min_le_left _ _))) fun j => ?_
  exact (abs_free_le z _ j).trans (lt_of_lt_of_le hd (min_le_right _ _)).le

#print axioms RoomIn.of_restriction

end Hilbert16.CleanRoom
