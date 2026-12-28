import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.RoomNear
import Hilbert16.CleanRoom.SolveRoom
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # Room for small absolute displacements of the inserted free variables -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag U : Type} {m₀ n₀ k₀ m n k d l : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {F : FlagSignature m k} {b : Space n} {c : Space l} {free : Fin k₀ ↪o Fin k}
  {C : PacketCore Tag F n b} {B : PacketRegimeWitness C}
  {D : PacketCore U F l c} {L : PacketRegimeWitness D}

/-- An absolute radius is required only in the free directions
other than the original free input positions. -/
def FreeRoomAt (C : PacketCore Tag F n b) (B : PacketRegimeWitness C) (free : Fin k₀ ↪o Fin k) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ z, dist z (packetFreeInput (B.point a)) < r →
    (∀ i, z (free i) = B.point a (Fin.natAdd n (free i))) → z ∈ C.freeDomain

theorem FreeRoomAt.of_all (all : Function.Surjective free) : FreeRoomAt C B free := by
  refine ⟨1, one_pos, Eventually.of_forall fun a z _ h => ?_⟩
  have eq : z = packetFreeInput (B.point a) := by
    funext j
    obtain ⟨i, rfl⟩ := all j
    exact h i
  rw [eq]
  exact ((C.real_domain_product _).mp (B.admissible a)).2

/-- All sufficiently close displacements through a cofinal cut
satisfy the old free room test, on the selected clock. -/
theorem FreeRoomAt.transfer (old : FreeRoomAt C B free) (t : ℕ → ℕ) (ht : StrictMono t)
    (same : ∀ a, packetFreeInput (L.point a) = packetFreeInput (B.point (t a)))
    (admit : ∀ᶠ a in atTop, ∀ z ∈ C.freeDomain,
      (∀ i, |z i - B.point a (Fin.natAdd n i)| ≤ 1) → z ∈ D.freeDomain) :
    FreeRoomAt D L free := by
  obtain ⟨r, hr, room⟩ := old
  refine ⟨min r 1, lt_min hr one_pos, ?_⟩
  filter_upwards [ht.tendsto_atTop.eventually (room.and admit)] with a ha z near fixed
  rw [same] at near
  refine ha.2 z (ha.1 z (lt_min_iff.mp near).1 (fun i => (fixed i).trans (congrFun (same a) _))) ?_
  intro i
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist z (packetFreeInput (B.point (t a))) i).trans (lt_min_iff.mp near).2.le

theorem FreeRoomAt.adjust (old : FreeRoomAt C B free) (offset : ℕ → Space (n + k))
    (small : Tendsto offset atTop (𝓝 0)) (fixed : ∀ a i, offset a (Fin.natAdd n (free i)) = 0)
    (regime : RegimeAt C (fun a => B.point a + offset a)) : FreeRoomAt C regime.choose free := by
  obtain ⟨r, hr, room⟩ := old
  refine ⟨r / 2, half_pos hr, ?_⟩
  filter_upwards [room, small.eventually (ball_mem_nhds _ (half_pos hr))] with a ha near z hz frozen
  rw [regime.choose_spec] at hz frozen
  have gap : dist (packetFreeInput (B.point a + offset a)) (packetFreeInput (B.point a)) < r / 2 := by
    apply lt_of_le_of_lt _ (mem_ball.mp near)
    refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
    have h := dist_le_pi_dist (offset a) 0 (Fin.natAdd n i)
    simpa only [packetFreeInput, Pi.add_apply, Pi.zero_apply, dist_eq_norm, add_sub_cancel_left, sub_zero] using h
  apply ha z ((dist_triangle _ _ _).trans_lt ((add_lt_add hz gap).trans_eq (add_halves r)))
  intro i
  exact (frozen i).trans (add_eq_left.mpr (fixed a i))

/-- The selected graph retains a uniform absolute free radius by
cofinality at all regimes in the previous product.
Source: `04-calculus.tex:223–241,943–953`, `05-elimination.tex:96–98,495–506`. -/
theorem FreeRoomAt.solved {q : ℕ} {u : Space q}
    {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
    {W : PacketRegimeWitness (Y 0).core} {idx : Fin q → Fin (d + 1)}
    {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx}
    (old : FreeRoomAt (Y 0).core W free)
    (step : ScheduledPreparedRegularStep (Stage.system Y idx ready reg) Y W) :
    FreeRoomAt (step.slots 0).core step.regime free := by
  apply old.transfer step.clock step.strict
  · intro a
    rw [step.regime_point]
    funext i
    exact Fin.append_right (fun j : Fin n => W.point (step.clock a) (Fin.castAdd k (Fin.castAdd q j)))
      (packetFreeInput (W.point (step.clock a))) i
  obtain ⟨r, hr, room⟩ := ordinary_free_box W
    (fun x => eraseGraphState x ∈ (step.slots 0).core.realDomain) step.cofinal 1
  filter_upwards [room] with a ha v hv near
  have hx : (Fin.append (Fin.append b u) v : Space ((n + q) + k)) ∈ (Y 0).core.realDomain := by
    refine ((Y 0).core.real_domain_product _).mpr ⟨?_, ?_⟩
    · simpa only [Fin.append_left] using (Y 0).core.ordinary_contains
    · simpa only [Fin.append_right] using hv
  have mem := ha _ hx (fun j => by simpa only [Fin.append_left, dist_self] using hr)
    (fun i => by simpa only [Fin.append_right] using near i)
  rw [Stage.Solution.eraseGraphState_append] at mem
  simpa only [Fin.append_right] using (((step.slots 0).core.real_domain_product _).mp mem).2

#print axioms FreeRoomAt.of_all
#print axioms FreeRoomAt.transfer
#print axioms FreeRoomAt.adjust
#print axioms FreeRoomAt.solved

end Hilbert16.CleanRoom
