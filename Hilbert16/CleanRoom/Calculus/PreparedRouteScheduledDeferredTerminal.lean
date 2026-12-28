import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPromotionReference
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRequest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionWeights
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixMap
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
import Hilbert16.CleanRoom.Threshold
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # Choosing active records before the floor is realized -/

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

open Hilbert16.FlagSequences ScheduledComparedLift


/-- Fix the chart reached by all active choices and the
reference point at the earlier occurrence of the transverse
equation. The point projects to the center of the original
request. The subsequent realization has not been chosen.
Source: `05-elimination.tex:636–658,836–849,870–880,984–1016`. -/
structure Terminal (V : C.VisibleCall) where
  last : ScheduledPreparedEndpoint source
  graph : last.GraphRecipe
  uncut : last.NoCut
  family : ScheduledRetestFamily last
  mark : Mark V last
  clock : ℕ → ℕ
  strict : StrictMono clock
  indices : last.chain.index = V.ambient.index ∘ clock
  center : ℕ → Space (mark.position.before.n + mark.position.before.k)
  near : mark.position.before.NearSamples mark.position.index center
  meet : ∀ a, mark.paired.project (center a) = V.line.center (clock a)
  error : FloorNegligible (alongFloor V.width clock strict)
    (fun a => center a - mark.position.input (last.anchors.point a))

namespace Terminal

variable {R} (T₀ : Terminal V)

def at_active {j : Fin (E.d+1)} (task : R.Request j V.width.value) : Terminal V where
  last := E
  graph := task.graph
  uncut := task.uncut
  family := task.family
  mark := R.mark
  clock := R.clock
  strict := R.strict
  indices := R.indices
  center := R.position.input ∘ E.anchors.point
  near := (E.chain.suffix_balls task.uncut R.position R.member).near_samples
  meet := R.center
  error := fun M => Eventually.of_forall fun a => by
    change ‖R.position.input (E.anchors.point a) - R.position.input (E.anchors.point a)‖ ≤ _
    rw [sub_self, norm_zero]
    exact pow_nonneg (V.width.positive (R.clock a)).le _

def physical (a : ℕ) :=
  T₀.mark.paired.referenceLine (Fin.last n) (T₀.center a) (V.line.step (T₀.clock a))

theorem project_physical (a : ℕ) :
    T₀.mark.paired.project (T₀.physical a) = V.ambient.endpoint.anchors.point (T₀.clock a) := by
  refine (T₀.mark.paired.project_line (Fin.last n) _ _).trans ?_
  have step := congrArg (fun x : Space (n+1+k) =>
    coordinateLine (Fin.castAdd k (Fin.last n)) x 1 (V.line.step (T₀.clock a))) (T₀.meet a)
  exact step.trans (V.line_hit _)

theorem near_physical : T₀.mark.position.before.NearSamples T₀.mark.position.index T₀.physical := by
  refine T₀.near.displaced ?_ (Eventually.of_forall fun a j => T₀.mark.paired.line_free _ _ _ _)
  have small := (V.line.small.comp T₀.strict.tendsto_atTop).abs
  rw [abs_zero] at small
  exact small.congr fun a => (T₀.mark.paired.line_dist _ _ _).symm

def w (a : ℕ) := scheduledSamples V.ambient.endpoint V.widthSlot (T₀.clock a)

/-- This calibration is made on the original physical input,
with all the active reference records fixed.
Source: `05-elimination.tex:387–400,836–849`. -/
theorem calibrate (floor : V.TransverseFloor) :
    ∃ (s : ℕ → ℕ) (Z : T₀.mark.position.before.Correction),
      StrictMono s ∧ Z.index = T₀.mark.position.index ∘ s ∧
      Z.result.chain.index = T₀.last.chain.index ∘ s ∧
      Z.result.GraphRecipe ∧ Z.result.NoCut ∧
      (∀ a, Z.result.anchors.point a = T₀.physical (s a)) ∧
      (∀ a, scheduledSamples Z.result (T₀.mark.paired.slot V.widthSlot) a = T₀.w (s a)) ∧
      ∃ Q : ScheduledPromotionReplay Z.result
        (packetOrdinaryFlag Z.result.field.core Z.result.anchors) (T₀.w ∘ s),
        Q.clock = Q.extension.subsequence ∧ ScheduledRebasedStart Q.extension Q.result ∧
        Nonempty Q.Calibrated := by
  have old := T₀.last.chain.earlier_uncut T₀.uncut _ T₀.mark.member
  obtain ⟨_, _, _, _, init, good⟩ := T₀.last.chain.suffix_map _ T₀.mark.member
  have pull := (T₀.near_physical.tendsto_source T₀.mark.position.strict).eventually T₀.mark.readings
  obtain ⟨s, Z, hs, index, points, read⟩ :=
    T₀.near_physical.correct T₀.mark.position.strict old pull
  have graph := Z.graph (good T₀.graph)
  have ok := Z.uncut old
  have current := T₀.family _ (Z.initial.trans init) graph ok
  have absW (a : ℕ) : |T₀.w a| = V.width.value (T₀.clock a) :=
    (V.ambient_width _).symm.trans (floor _).symm
  have small : Tendsto (T₀.w ∘ s) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      ((V.width.tends_zero.comp (T₀.strict.comp hs).tendsto_atTop).congr fun a => ?_)
    exact (absW _).symm.trans (Real.norm_eq_abs _).symm
  have ne : ∀ᶠ a in atTop, (T₀.w ∘ s) a ≠ 0 :=
    Eventually.of_forall fun a => abs_pos.mp ((V.width.positive _).trans_eq (absW (s a)).symm)
  obtain ⟨Q, selected, prior, _, cal⟩ := current.calibrate graph ok _ small ne
  refine ⟨s, Z, hs, index, ?_, graph, ok, points, ?_, Q, selected, prior, cal⟩
  · rw [Z.clock, index, T₀.last.chain.path_index _ T₀.mark.member]
    rfl
  · intro a
    refine (congrArg (T₀.mark.position.before.slots (T₀.mark.paired.slot V.widthSlot)).value
      (points a)).trans (((read a).self_of_nhds.value V.widthSlot).trans ?_)
    exact congrArg (C.center.ambient.endpoint.slots V.widthSlot).value (T₀.project_physical _)

end Terminal

#print axioms Terminal.at_active
#print axioms Terminal.project_physical
#print axioms Terminal.near_physical
#print axioms Terminal.calibrate

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
