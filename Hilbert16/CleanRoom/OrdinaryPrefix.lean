import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.JetNeighborhood
import Hilbert16.CleanRoom.JetPrefix
import Hilbert16.CleanRoom.JetsAlong
import Hilbert16.CleanRoom.OrdinaryVariation
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PowerMovePrefix
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrackingChange
/-! # Transport of a small ordinary displacement along the old prefix

At the trial arguments the original free inputs remain unchanged.
The positive-order derivatives of the prefix are bounded on an
ordinary neighborhood, so an error of arbitrarily high power
remains small after projection to the lower arguments.
Source: `05-elimination.tex:319–332,439–493,508–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint.Earlier

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {J U : Endpoint source}
  {x y : ℕ → Space (U.n + U.k)} {w : ℕ → ℝ} {s : ℕ → ℕ}

theorem ordinary_move (old : J.Earlier U) (track : Tracks U.anchors.point U.b x s)
    (inside : ∀ᶠ i in atTop, x i ∈ U.field.core.realDomain)
    (units : ∀ᶠ i in atTop, 0 < w i ∧ w i ≤ 1)
    (fixed : ∀ᶠ i in atTop, y i ∈ frozenSlice id x i)
    (move : PowerMove x y w accuracy) :
    PowerMove (J.inputAt U old ∘ x) (J.inputAt U old ∘ y) w accuracy := by
  have weak := units.mono fun _ h => And.intro h.1.le h.2
  obtain ⟨c, hc, bound⟩ := U.ordinary_room_at track inside weak
  have room : RoomIn x w accuracy (frozenSlice id x) U.field.core.realDomain := by
    refine ⟨c, hc, ?_⟩
    filter_upwards [bound, units] with i hi hu t ht
    refine hi ⟨?_, ht.2⟩
    have le : c * w i ^ accuracy ≤ c * w i ^ 0 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1.le hu.2 (Nat.zero_le _)) hc.le
    exact (mem_ball.mp ht.1).trans_le le
  refine move.map fixed (Eventually.of_forall (frozenSlice_anchor _ _)) (frozenSlice_convex _ _)
    (fun l => ?_) units
  exact growDIn_of_tracking track.2.1
    (fun _ _ tr dom => (old.jets_along (track.trans tr) dom 1).apply l) room weak

#print axioms ordinary_move

end Hilbert16.CleanRoom.Endpoint.Earlier
