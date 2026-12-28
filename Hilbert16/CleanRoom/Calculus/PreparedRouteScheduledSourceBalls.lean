import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRoomIn
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Root
/-! # Ordinary neighborhoods at successive positions of a calculation -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace ScheduledPreparedEndpoint

variable {E D G : ScheduledPreparedEndpoint source}

/-- Only the original free positions are held fixed. -/
def sourceBall (E : ScheduledPreparedEndpoint source) (r : ℝ) (a : ℕ) :=
  ball (E.anchors.point a) r ∩ frozenSlice E.oldFree E.anchors.point a

theorem NoCut.sourceBall (uncut : E.NoCut) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, E.sourceBall r a ⊆ E.field.core.realDomain := by
  simpa only [ScheduledPreparedEndpoint.sourceBall, RoomIn, region, pow_zero, mul_one]
    using uncut.room (fun _ => 1)

/-- A fixed ordinary neighborhood at the earlier position admits
every input from a fixed smaller neighborhood at the current position.
The two samples need not correspond exactly under the map.
Source: `05-elimination.tex:43–58,436–443,495–506`. -/
def SendsBalls (E D : ScheduledPreparedEndpoint source)
    (f : Space (E.n + E.k) → Space (D.n + D.k)) (s : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop,
    MapsTo f (E.sourceBall r a) (D.sourceBall ε (s a))

theorem SendsBalls.comp {f : Space (E.n + E.k) → Space (D.n + D.k)}
    {g : Space (D.n + D.k) → Space (G.n + G.k)} {s t : ℕ → ℕ}
    (next : D.SendsBalls G g t) (prev : E.SendsBalls D f s) (strict : StrictMono s) :
    E.SendsBalls G (g ∘ f) (t ∘ s) := by
  intro ε hε
  obtain ⟨r, hr, after⟩ := next ε hε
  obtain ⟨δ, hδ, before⟩ := prev r hr
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [before, strict.tendsto_atTop.eventually after] with a first last
  exact last.comp first

end ScheduledPreparedEndpoint

namespace ScheduledPreparedChain

variable {Tag Tag' : Type} {m k n d l e : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}
  {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {Z : Fin (e + 1) → RealPacketField Tag' F l c} {C : PacketRegimeWitness (Z 0).core}

/-- The ordinary limit on every regime gives a uniform room in
the ordinary and added free inputs at the chosen samples.
Source: `04-calculus.tex:561–586,675–687`, `05-elimination.tex:383–400,436–443,495–506`. -/
theorem sends_of_limit (H : ScheduledPreparedChain source free Y B)
    (J : ScheduledPreparedChain source free Z C) (uncut : H.endpoint.NoCut)
    (f : Space (n + k) → Space (l + k)) (s : ℕ → ℕ) (strict : StrictMono s)
    (ordinary : ∀ W : PacketRegimeWitness (Y 0).core,
      Tendsto (fun a => packetOrdinaryInput (f (W.point a))) atTop (𝓝 c))
    (keep : ∀ x ∈ (Y 0).core.realDomain, ∀ i, f x (Fin.natAdd l i) = x (Fin.natAdd n i))
    (samples : ∀ a i, B.point a (Fin.natAdd n i) = C.point (s a) (Fin.natAdd l i)) :
    H.endpoint.SendsBalls J.endpoint f s := by
  intro ε hε
  have pos := half_pos hε
  obtain ⟨r, hr, test⟩ := ordinary_free_box B
    (fun x => packetOrdinaryInput (f x) ∈ ball c (ε / 2))
    (fun W => (ordinary W).eventually (ball_mem_nhds _ pos)) ε
  obtain ⟨t, ht, inside⟩ := uncut.sourceBall
  refine ⟨min t (min (r / 2) ε), lt_min ht (lt_min (half_pos hr) hε), ?_⟩
  filter_upwards [inside, test, B.ordinary_converges.eventually (ball_mem_nhds _ (half_pos hr)),
    strict.tendsto_atTop.eventually (C.ordinary_converges.eventually (ball_mem_nhds _ pos))]
    with a room check old new
  intro x hx
  have near : dist x (B.point a) < min t (min (r / 2) ε) := mem_ball.mp hx.1
  obtain ⟨adm, tight⟩ := lt_min_iff.mp near
  obtain ⟨tiny, close⟩ := lt_min_iff.mp tight
  have legal : x ∈ (Y 0).core.realDomain := room ⟨mem_ball.mpr adm, hx.2⟩
  have read : packetOrdinaryInput (f x) ∈ ball c (ε / 2) := by
    refine check x legal (fun j => ?_) (fun i => ?_)
    · have h := (dist_le_pi_dist (packetOrdinaryInput (B.point a)) b j).trans_lt (mem_ball.mp old)
      exact (dist_triangle _ (B.point a (Fin.castAdd k j)) _).trans_lt
        ((add_lt_add ((dist_le_pi_dist x (B.point a) _).trans_lt tiny) h).trans_eq (add_halves r))
    · rw [← Real.dist_eq]
      exact ((dist_le_pi_dist x (B.point a) _).trans_lt close).le
  have ord : dist (packetOrdinaryInput (f x)) (packetOrdinaryInput (C.point (s a))) < ε :=
    (dist_triangle _ c _).trans_lt
      ((add_lt_add (mem_ball.mp read) (by rw [dist_comm]; exact mem_ball.mp new)).trans_eq (add_halves ε))
  refine ⟨mem_ball.mpr ((dist_pi_lt_iff hε).mpr ?_), fun i => ?_⟩
  · intro j
    change Fin (l + k) at j
    induction j using Fin.addCases with
    | left j => exact (dist_le_pi_dist (packetOrdinaryInput (f x)) (packetOrdinaryInput (C.point (s a))) j).trans_lt ord
    | right i =>
      change dist (f x (Fin.natAdd l i)) (C.point (s a) (Fin.natAdd l i)) < ε
      rw [keep x legal, ← samples]
      exact (dist_le_pi_dist x (B.point a) (Fin.natAdd n i)).trans_lt close
  · change f x (Fin.natAdd l (free i)) = C.point (s a) (Fin.natAdd l (free i))
    rw [keep x legal, ← samples]
    exact hx.2 i

#print axioms sends_of_limit

end ScheduledPreparedChain

#print axioms ScheduledPreparedEndpoint.SendsBalls.comp

end Hilbert16.CleanRoom
