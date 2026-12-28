import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteReverseReplayAccuracy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.EliminationCharts.TaylorErrors
/-! # Differentiated Taylor comparison with the current width -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula Hilbert16.LocalElimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {s : ℕ → ℕ} {z : ℕ → Space (D.n + D.k)}

theorem NearSamples.tracks (near : D.NearSamples s z) (strict : StrictMono s) :
    Tracks D.anchors.point D.b z s := by
  refine ⟨strict.tendsto_atTop, D.source_ordinary.comp (near.tendsto_source strict), ?_⟩
  intro ε pos
  filter_upwards [near ε pos] with a ha i
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist (z a) (D.anchors.point (s a)) _).trans_lt (mem_ball.mp ha.1)

/-- The Taylor depth is chosen once. The estimate holds on one
ordinary neighborhood whenever the actual transverse argument is
bounded by the width at that point. All derivatives here are taken
in the full independent product before substitution.
Source: `05-elimination.tex:264–281,295–317,383–386`. -/
theorem NoCut.taylor_accuracy (uncut : D.NoCut)
    {f : Space (D.n + D.k) → ℝ} (read : ScheduledPreparedState.Reading D.slots D.anchors f)
    (pos : (read.next.fields read.slot).Positive) (axis : Fin D.n)
    (order accuracy : ℕ) {L : ℝ} (hL : 0 < L)
    {W : Space (D.n + D.k) → ℝ} (positive : ∀ᶠ x in D.sourceFilter, 0 < W x)
    (small : Tendsto W D.sourceFilter (𝓝 0)) :
    let ξ := Fin.castAdd D.k axis
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in D.sourceFilter, |x ξ| ≤ L * W x →
      ∀ q ≤ order, ‖iteratedFDeriv ℝ q (reverseTaylorError ξ (accuracy + order + 1) f) x‖ ≤
        K * W x ^ accuracy := by
  intro ξ
  obtain ⟨K, hK, compare⟩ := Route.prepared_reverseTaylor_accuracy (B := D.anchors)
    (read.next.ready.1.complex read.slot) read.restriction read.value_on_result pos axis order accuracy L hL
  refine ⟨K, hK, source_of_sequences ?_⟩
  intro s z hs near
  have inputs := near.tendsto_source hs
  by_contra fail
  have good := inputs.eventually (positive.and (small.eventually (ge_mem_nhds one_pos)))
  obtain ⟨t, ht, bad⟩ := extraction_of_frequently_atTop ((not_eventually.mp fail).and_eventually good)
  let ρ : NumericalWidth :=
    ⟨W ∘ z ∘ t, fun a => (bad a).2.1, fun a => (bad a).2.2, (small.comp inputs).comp ht.tendsto_atTop⟩
  have current : D.NearSamples (s ∘ t) (z ∘ t) := fun ε pos => ht.tendsto_atTop.eventually (near ε pos)
  have size (a : ℕ) : |(z ∘ t) a ξ| ≤ L * ρ.value a := of_not_not fun h => (bad a).1 fun h' => (h h').elim
  obtain ⟨a, holds⟩ := (compare (z ∘ t) (s ∘ t) ρ (current.tracks (hs.comp ht))
    ((inputs.comp ht.tendsto_atTop).eventually uncut.source_inside) (Eventually.of_forall size)).exists
  exact (bad a).1 (fun _ => holds)

#print axioms NearSamples.tracks
#print axioms NoCut.taylor_accuracy

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
