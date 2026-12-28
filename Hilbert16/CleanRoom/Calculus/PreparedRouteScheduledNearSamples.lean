import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedRegime
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Changing the reference at a prescribed position -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} {s : ℕ → ℕ}
  {x y : ℕ → Space (D.n + D.k)}

/-- At the specified indices the original free positions are fixed
and every other displacement tends to zero. -/
def NearSamples (D : ScheduledPreparedEndpoint source) (s : ℕ → ℕ) (x : ℕ → Space (D.n + D.k)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ a in atTop, x a ∈ D.sourceBall ε (s a)

theorem SendsBalls.near_samples {f : Space (E.n + E.k) → Space (D.n + D.k)}
    (maps : E.SendsBalls D f s) : D.NearSamples s (f ∘ E.anchors.point) := by
  intro ε pos
  obtain ⟨r, hr, room⟩ := maps ε pos
  exact room.mono fun a ha => ha ⟨mem_ball_self hr, fun _ => rfl⟩

namespace NearSamples

theorem displaced (near : D.NearSamples s x) (small : Tendsto (fun a => dist (y a) (x a)) atTop (𝓝 0))
    (fixed : ∀ᶠ a in atTop, ∀ i, y a (Fin.natAdd D.n (D.oldFree i)) = x a (Fin.natAdd D.n (D.oldFree i))) :
    D.NearSamples s y := by
  intro ε pos
  filter_upwards [near _ (half_pos pos), small.eventually (gt_mem_nhds (half_pos pos)), fixed]
    with a hx close same
  exact ⟨mem_ball.mpr ((dist_triangle _ (x a) _).trans_lt
    ((add_lt_add close (mem_ball.mp hx.1)).trans_eq (add_halves ε))), fun i => (same i).trans (hx.2 i)⟩

theorem tendsto_source (near : D.NearSamples s x) (strict : StrictMono s) :
    Tendsto x atTop D.sourceFilter := by
  apply tendsto_def.mpr
  intro t ht
  obtain ⟨r, hr, room⟩ := (D.source_eventually (test := fun z => z ∈ t)).mp ht
  exact ((strict.tendsto_atTop.eventually room).and (near r hr)).mono fun a h => h.1 _ h.2

/-- Select the actual reference points as new samples of the earlier
chart. Only the original free positions have to remain exactly fixed.
Source: `05-elimination.tex:233–269,387–400`. -/
theorem correct (near : D.NearSamples s x) (strict : StrictMono s) (uncut : D.NoCut)
    {ok : ℕ → Prop} (late : ∀ᶠ a in atTop, ok a) :
    ∃ (t : ℕ → ℕ) (C : D.Correction), StrictMono t ∧ C.index = s ∘ t ∧
      (∀ a, C.result.anchors.point a = x (t a)) ∧ ∀ a, ok (t a) := by
  let u (a : ℕ) := x a - D.anchors.point (s a)
  have small : Tendsto u atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε pos => (near ε pos).mono fun a h => ?_
    rw [dist_zero_right, show u a = x a - D.anchors.point (s a) from rfl, ← dist_eq_norm]
    exact mem_ball.mp h.1
  obtain ⟨N, tail⟩ := eventually_atTop.mp (near 1 one_pos)
  let v (a : ℕ) := a + N
  have hv : StrictMono v := fun _ _ h => Nat.add_lt_add_right h _
  have fixed (a : ℕ) (i : Fin k) : u (v a) (Fin.natAdd D.n (D.oldFree i)) = 0 :=
    sub_eq_zero.mpr ((tail (v a) (Nat.le_add_left _ _)).2 i)
  obtain ⟨w, hw, good, regime⟩ := uncut.corrected_regime (strict.comp hv) (u ∘ v)
    (small.comp hv.tendsto_atTop) fixed (hv.tendsto_atTop.eventually late)
  let C : D.Correction := ⟨s ∘ v ∘ w, strict.comp (hv.comp hw), u ∘ v ∘ w,
    small.comp (hv.comp hw).tendsto_atTop, fun a => fixed (w a), regime⟩
  refine ⟨v ∘ w, C, hv.comp hw, rfl, fun a => ?_, good⟩
  rw [C.point]
  change D.anchors.point (s (v (w a))) + (x (v (w a)) - D.anchors.point (s (v (w a)))) = x (v (w a))
  abel

end NearSamples

#print axioms SendsBalls.near_samples
#print axioms NearSamples.displaced
#print axioms NearSamples.tendsto_source
#print axioms NearSamples.correct

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
