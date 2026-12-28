import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthGraph
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Root
/-! # Room with only the original free coordinates fixed -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T Tag : Type} {m₀ n₀ k₀ m n k : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
  {C : PacketCore Tag F n b} {B : PacketRegimeWitness C}

/-- The product room admits a fixed-radius ball with only the original
free coordinates held constant. In particular this source radius is
independent of a subsequent choice of numerical floor.
Source: `05-elimination.tex:84–98,439–477,495–506,649–673`. -/
theorem FreeRoomAt.room (existsFree : FreeRoomAt C B free) (ρ : ℕ → ℝ) :
    RoomIn B.point ρ 0 (frozenSlice free B.point) C.realDomain := by
  obtain ⟨r, hr, room⟩ := Metric.isOpen_iff.mp C.ordinaryDomain_open b C.ordinary_contains
  obtain ⟨s, hs, freeRoom⟩ := existsFree
  refine ⟨min (r / 2) s, lt_min (half_pos hr) hs, ?_⟩
  filter_upwards [B.ordinary_converges.eventually (ball_mem_nhds b (half_pos hr)), freeRoom] with a near fr
  intro y hy
  have bound : dist y (B.point a) < min (r / 2) s := by simpa [region] using hy.1
  have ord : dist (packetOrdinaryInput y) (packetOrdinaryInput (B.point a)) ≤ dist y (B.point a) :=
    (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist _ _ (Fin.castAdd k j)
  have input : dist (packetFreeInput y) (packetFreeInput (B.point a)) ≤ dist y (B.point a) :=
    (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist _ _ (Fin.natAdd n j)
  refine (C.real_domain_product y).mpr ⟨room (mem_ball.mpr ?_), fr _ (input.trans_lt (lt_min_iff.mp bound).2) hy.2⟩
  exact (dist_triangle (packetOrdinaryInput y) (packetOrdinaryInput (B.point a)) b).trans_lt
    ((add_lt_add (ord.trans_lt (lt_min_iff.mp bound).1) (mem_ball.mp near)).trans_eq (add_halves r))

theorem ScheduledPreparedEndpoint.NoCut.room {E : ScheduledPreparedEndpoint source} (uncut : E.NoCut)
    (ρ : ℕ → ℝ) :
    RoomIn E.anchors.point ρ 0 (frozenSlice E.oldFree E.anchors.point) E.field.core.realDomain :=
  (E.chain.free_room uncut).room ρ

namespace Route.ScheduledPromotionReplay

variable {E : ScheduledPreparedEndpoint source} {r : ℕ} {O : OrdinaryFlag E.F r} {w : ℕ → ℝ}
  {R : ScheduledPromotionReplay E O w} {i : Fin (E.d + 1)}
  {U : R.Calibrated} (G : U.Solution i)

/-- Both products of the transverse replacement admit the inserted
free directions in addition to the ordinary inputs. This includes
a replacement by a free residual. No bounds on the inverse are needed
for these domain inclusions.
Source: `05-elimination.tex:103–135,439–477,495–506,725–729`. -/
theorem Calibrated.Solution.rooms (uncut : E.NoCut) (ρ : ℕ → ℝ) :
    RoomIn R.result.anchors.point ρ 0 (frozenSlice R.result.oldFree R.result.anchors.point)
      R.result.field.core.realDomain ∧
    RoomIn G.result.anchors.point ρ 0 (frozenSlice G.result.oldFree G.result.anchors.point)
      G.result.field.core.realDomain :=
  ⟨(R.history.noCut uncut).room ρ, (G.uncut (R.history.noCut uncut)).room ρ⟩

#print axioms FreeRoomAt.room
#print axioms ScheduledPreparedEndpoint.NoCut.room
#print axioms Calibrated.Solution.rooms

end Route.ScheduledPromotionReplay

end Hilbert16.CleanRoom
