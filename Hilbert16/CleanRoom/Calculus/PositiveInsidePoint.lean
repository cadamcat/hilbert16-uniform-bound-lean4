import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveCoupledZero
/-! # The glued value inside one band, at one point

On a coupled packet, a point of the room of a band at or below the inner edge of its own collar is either at or above
the outer edge of the collar of the previous band, where the glued value is the piece of the band, or inside that
collar, where the glued value lies within the difference of the two adjacent pieces from the piece of the band. So the
glued value is the piece of the band up to the gap of the previous band on its collar only.
Source: `03-separation.tex:270–294,1288–1299`; `04-calculus.tex:561–575`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- On the closed interior of a band the glued value is the piece of that band. -/
theorem coupled_value_eq_piece_of_closedInterior {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {p : Fin m} {ell : Space m} {H : RateThreshold m}
    (P : CoupledPacket E sign p ell H) (j : Fin m) (hj : j ≤ p) {z : ℂ}
    (closed : z ∈ coupledClosedInterior T.geometry sign j p) (domain : z ∈ coupledDomain T.geometry sign p)
    (window : T.InWindow H z.re) : P.value z = (P.piece j hj).jet [] z :=
  (P.closed_interior_local j hj z closed domain window).eq_of_nhds

/-- A point of the room of the first band at or below the inner edge of its own collar has the glued value of the
first piece. -/
theorem coupled_value_eq_piece_zero {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {p : Fin m} {ell : Space m} {H : RateThreshold m}
    (P : CoupledPacket E sign p ell H) (j : Fin m) (hj : j ≤ p) (first : j.val = 0) {z : ℂ}
    (room : z ∈ (T.geometry.room sign j).domain)
    (below : j < p → signedHeight sign z ≤ (T.geometry.room sign j).good z.re -
      (T.geometry.room sign j).collarWidth z.re)
    (domain : z ∈ coupledDomain T.geometry sign p) (window : T.InWindow H z.re) :
    P.value z = (P.piece j hj).jet [] z :=
  coupled_value_eq_piece_of_closedInterior P j hj
    ⟨room, fun h => absurd first (Nat.pos_iff_ne_zero.mp h), below⟩ domain window

/-- A point of the room of band `j + 1` at or below the inner edge of its own collar has the glued value within `δ`
of the piece of band `j + 1`, when the two adjacent pieces differ by at most `δ` on the collar of band `j`.
Source: `03-separation.tex:270–294`; `04-calculus.tex:561–575`. -/
theorem norm_coupled_value_sub_piece_succ_le {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {p : Fin m} {ell : Space m} {H : RateThreshold m}
    (P : CoupledPacket E sign p ell H) (j : Fin m) (hj : j < p) {z : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (room : z ∈ (T.geometry.room sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩).domain)
    (below : (⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩ : Fin m) < p →
      signedHeight sign z ≤
        (T.geometry.room sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩).good z.re -
        (T.geometry.room sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩).collarWidth z.re)
    (domain : z ∈ coupledDomain T.geometry sign p) (window : T.InWindow H z.re)
    (gap : z ∈ (T.geometry.room sign j).collar →
      ‖(P.piece j hj.le).jet [] z - (P.piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
        (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤ δ) :
    ‖P.value z - (P.piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
        (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤ δ := by
  set G := T.geometry
  have hstart : G.commonStart < z.re := G.commonStart_lt_of_mem_room room
  by_cases hc : (G.room sign j).good z.re + (G.room sign j).collarWidth z.re ≤ signedHeight sign z
  · rw [coupled_value_eq_piece_of_closedInterior P _
      (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj) ⟨room, fun _ => hc, below⟩ domain window, sub_self,
      norm_zero]
    exact hδ
  · replace hc := not_le.mp hc
    have entering := G.entering_boundary sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
      (Nat.succ_pos _) z.re hstart
    have hlow : (G.room sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩).lower z.re <
        signedHeight sign z := room.2.1
    change _ = (G.room sign j).good z.re - (G.room sign j).collarWidth z.re at entering
    have hpast : (G.room sign j).start < z.re := by rw [G.common_start sign j]; exact hstart
    have hord := (G.room sign j).ordered z.re hpast
    have hsw := (G.room sign j).side_positive z.re hpast
    have h1 := hord.1
    have h2 := hord.2.1
    have h3 := hord.2.2
    have collar : z ∈ (G.room sign j).collar := by
      refine ⟨⟨hpast, by linarith, by linarith⟩, ?_⟩
      rw [abs_lt]
      constructor <;> linarith
    exact (coupled_value_sub_next_le P j hj collar domain window).trans (gap collar)

#print axioms coupled_value_eq_piece_of_closedInterior
#print axioms coupled_value_eq_piece_zero
#print axioms norm_coupled_value_sub_piece_succ_le

end Hilbert16.CleanRoom
