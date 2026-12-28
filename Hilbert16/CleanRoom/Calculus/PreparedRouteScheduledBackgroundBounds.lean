import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BackgroundNeighborhood
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixBall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
/-! # Background derivatives at the independent inputs of the current chart -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {s : ℕ → ℕ} {z : ℕ → Space (D.n + D.k)}

/-- A test valid on the independent product remains valid on every
shrinking ball about the actual reference inputs, with only the
original free positions fixed. Source: `05-elimination.tex:120–131,383–400`. -/
theorem NearSamples.on_balls (near : D.NearSamples s z) (strict : StrictMono s)
    {r : ℕ → ℝ} (small : Tendsto r atTop (𝓝 0)) {test : Space (D.n + D.k) → Prop}
    (valid : ∀ᶠ x in D.sourceFilter, test x) :
    ∀ᶠ a in atTop, ∀ x ∈ ball (z a) (r a) ∩ frozenSlice D.oldFree z a, test x := by
  obtain ⟨ε, pos, ok⟩ := D.source_eventually.mp valid
  filter_upwards [near _ (half_pos pos), strict.tendsto_atTop.eventually ok,
    small.eventually (gt_mem_nhds (half_pos pos))] with a close check tiny x hx
  refine check x ⟨mem_ball.mpr ?_, fun i => (hx.2 i).trans (close.2 i)⟩
  exact (dist_triangle x (z a) _).trans_lt
    ((add_lt_add ((mem_ball.mp hx.1).trans tiny) (mem_ball.mp close.1)).trans_eq (add_halves ε))

/-- The selected packet datum at the current stage bounds the
background derivatives, including the free directions. One bound
works for all rows and every order up to the request.
Source: `04-calculus.tex:141–158,197–205`, `05-elimination.tex:120–131,156–173`. -/
theorem NoCut.background_bounds (uncut : D.NoCut) (order : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x in D.sourceFilter, ∀ i, ∀ j ≤ order,
      ‖iteratedFDeriv ℝ j (fun y => D.field.core.realBackgroundFunction y i) x‖ ≤ K := by
  have each (j : Fin (order + 1)) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in D.sourceFilter, ∀ i,
      ‖iteratedFDeriv ℝ j.val (fun y => D.field.core.realBackgroundFunction y i) x‖ ≤ K := by
    obtain ⟨r, K, hr, hK, bound⟩ := Background.neighborhood (D.chain.rawReady.1.complex 0) D.anchors j.val
    refine ⟨K, hK, ?_⟩
    obtain ⟨t, ht, inside⟩ := uncut.sourceBall
    refine D.source_eventually.mpr ⟨min r t, lt_min hr ht, ?_⟩
    filter_upwards [inside, bound] with a room jets x hx
    exact jets x (room (sourceBall_mono (min_le_right _ _) a hx))
      ((mem_ball.mp hx.1).trans_le (min_le_left _ _))
  choose K pos bound using each
  refine ⟨∑ j, K j, Finset.sum_nonneg fun j _ => (pos j).le, ?_⟩
  filter_upwards [eventually_all.mpr bound] with x hx i j hj
  let d : Fin (order + 1) := ⟨j, Nat.lt_succ_iff.mpr hj⟩
  exact (hx d i).trans (Finset.single_le_sum (f := K) (fun u _ => (pos u).le) (Finset.mem_univ d))

theorem NearSamples.background_jets (near : D.NearSamples s z) (strict : StrictMono s)
    (uncut : D.NoCut) {r : ℕ → ℝ} (small : Tendsto r atTop (𝓝 0))
    (w : ℕ → ℝ) (order : ℕ) (i : Fin D.m) :
    LogJetBound (fun a => ball (z a) (r a) ∩ frozenSlice D.oldFree z a) w order
      (fun x => D.field.core.realBackgroundFunction x i) := by
  obtain ⟨K, pos, bound⟩ := uncut.background_bounds order
  refine ⟨K, pos, 0, ?_⟩
  filter_upwards [near.on_balls strict small bound] with a ha x hx j _ le
  rw [pow_zero, mul_one]
  exact ha x hx i j le

#print axioms NearSamples.on_balls
#print axioms NoCut.background_bounds
#print axioms NearSamples.background_jets

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
