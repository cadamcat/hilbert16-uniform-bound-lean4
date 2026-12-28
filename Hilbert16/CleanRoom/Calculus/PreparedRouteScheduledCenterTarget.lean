import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLineStep
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # Returning to the physical point without changing the lower records -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

def target (a : ℕ) :=
  R.paired.referenceLine (Fin.last n) (R.position.input (E.anchors.point a)) (V.line.step (R.clock a))

theorem project_target (a : ℕ) :
    R.paired.project (R.target a) = V.ambient.endpoint.anchors.point (R.clock a) := by
  refine (R.paired.project_line (Fin.last n) _ _).trans ?_
  have step := congrArg (fun x : Space (n + 1 + k) =>
    coordinateLine (Fin.castAdd k (Fin.last n)) x 1 (V.line.step (R.clock a))) (R.center a)
  exact step.trans (V.line_hit _)

theorem near_target (uncut : E.NoCut) :
    R.position.before.NearSamples R.position.index R.target := by
  have near := (E.chain.suffix_balls uncut R.position R.member).near_samples
  refine near.displaced ?_ (Eventually.of_forall fun a j => R.paired.line_free _ _ _ _)
  have small := (V.line.small.comp R.strict.tendsto_atTop).abs
  rw [abs_zero] at small
  exact small.congr fun a => (R.paired.line_dist _ _ _).symm

/-- At the target with the center records held fixed, the earlier
coordinate measures the original transverse value, and the original
root map reads exactly the physical input.
Source: `05-elimination.tex:387–400,737–767`. -/
theorem target_read (uncut : E.NoCut) :
    ∀ᶠ a in atTop, R.paired.AtPoint (R.target a) ∧
      (R.position.before.slots (R.paired.slot V.widthSlot)).value (R.target a) =
        scheduledSamples V.ambient.endpoint V.widthSlot (R.clock a) ∧
      R.position.before.chain.rootMap.map (R.target a) =
        V.ambient.rootMap.map (V.ambient.endpoint.anchors.point (R.clock a)) := by
  filter_upwards [((R.near_target uncut).tendsto_source R.position.strict).eventually R.readings]
    with a germ
  have atPoint := germ.self_of_nhds
  refine ⟨atPoint, (atPoint.value V.widthSlot).trans ?_, atPoint.map.trans ?_⟩
  · exact congrArg (C.center.ambient.endpoint.slots V.widthSlot).value (R.project_target a)
  · exact congrArg C.center.ambient.rootMap.map (R.project_target a)

theorem target_bound (high : 1 < p) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ a in atTop, dist (R.target a) (R.position.input (E.anchors.point a)) ≤
      M * |scheduledSamples V.ambient.endpoint V.widthSlot (R.clock a)| := by
  obtain ⟨M, pos, bound⟩ := V.line.step_bound high
  refine ⟨M, pos, ?_⟩
  filter_upwards [R.strict.tendsto_atTop.eventually bound] with a ha
  have eq : |scheduledSamples V.ambient.endpoint V.widthSlot (R.clock a)| = |V.line.transverse (R.clock a)| :=
    (V.ambient_width _).symm
  exact (R.paired.line_dist (Fin.last n) _ _).trans_le
    (ha.trans_eq (congrArg (M * ·) eq.symm))

#print axioms project_target
#print axioms near_target
#print axioms target_read
#print axioms target_bound

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
