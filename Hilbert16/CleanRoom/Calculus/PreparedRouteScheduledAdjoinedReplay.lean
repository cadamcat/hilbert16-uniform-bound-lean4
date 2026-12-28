import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAdjoinedDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAdjoinedPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTrack
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassivePair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixAnalytic
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Earlier inputs through the completed thickness replay -/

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


variable {Tag' : Type} {m' k' n' d' : ℕ} {F' : FlagSignature m' k'} {free' : Fin k₀ ↪o Fin k'}
    {b' : Space n'} {u' : Space 1}
    {Y' : Fin (d'+1) → RealPacketField Tag' F' (n'+1) (Fin.append b' u')}
    {B' : PacketRegimeWitness (Y' 0).core} {H' : ScheduledPreparedChain source free' Y' B'}
    {i' : Fin (d'+1)} {p' l' : ℕ} {C' : ScheduledEvenCenter H' i' p' l'} {V' : C'.VisibleCall}


namespace Independent

variable {R} {ρ : ℕ → ℝ} (U : R.Independent ρ)
    (M : Mark V' R.position.before)

def auxiliary (x : Space (U.prepared.result.n+U.prepared.result.k)) :=
  U.prepared.openInput.input x U.parameter

def exposed (x : Space (U.prepared.result.n+U.prepared.result.k)) :=
  x (Fin.castAdd U.prepared.result.k U.argument.axis)

abbrev Paired :=
  M.Pair U.prepared.result U.argument.input U.auxiliary U.exposed U.argument.node

theorem paired_inputs (graph : U.input.GraphRecipe)
    (one : U.input.n+U.input.k = R.position.before.n+R.position.before.k+1)
    (fresh : U.parameter ∉ range U.paired.position) : Nonempty (U.Paired M) :=
  M.prepare (Z := U.change) U.prepared U.old graph U.chronological one fresh

variable {U M} (P : U.Paired M) {order target : ℕ} (L : U.Lift order target)
    (Z : L.result.Correction)

theorem corrected_read :
    ∀ᶠ x in Z.result.sourceFilter, ∀ᶠ y in 𝓝 x,
      P.g.project ((P.prior.corrected L Z).position.input y) = M.position.input (L.physical y) := by
  filter_upwards [(L.corrected_inputs Z).eventually P.read, (Z.uncut L.pair.uncut).source_inside]
    with x h hx
  exact (L.complete.analytic _ hx).continuousAt.eventually h

theorem corrected_previous :
    ∀ᶠ x in Z.result.sourceFilter,
      (P.prior.corrected L Z).input =ᶠ[𝓝 x] M.input ∘ L.physical := by
  filter_upwards [corrected_read P L Z] with x h
  filter_upwards [h] with y on
  change P.prior.paired.project _ = _
  rw [P.names]
  exact (M.paired.comp_project P.g _).trans (congrArg M.paired.project on)

set_option maxHeartbeats 1300000 in
/-- At every corrected input the error in the earlier passive
column is bounded using just the physical input and the two new
ordinary arguments. The constant may depend on the replay.
Source: `05-elimination.tex:636–673,870–898,936–968`. -/
theorem corrected_column {ξ : Fin (R.position.before.n+R.position.before.k)}
    {η : Fin (M.position.before.n+M.position.before.k)}
    (held : ScheduledPassivePair R.position.before M.position ξ η) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ x in Z.result.sourceFilter, ∀ v, ∀ ε : ℝ, 0 ≤ ε →
      ‖fderiv ℝ L.physical x v - Pi.single ξ 1‖ ≤ ε →
      ‖fderiv ℝ (U.auxiliary ∘ L.complete.map) x v‖ ≤ ε →
      ‖fderiv ℝ (U.exposed ∘ L.complete.map) x v‖ ≤ ε →
      ‖fderiv ℝ (P.prior.position.input ∘ L.complete.map) x v - Pi.single (P.g.position η) 1‖ ≤ B * ε := by
  have move := L.corrected_inputs Z
  have prior := (U.argument.maps.tendsto_source U.argument.strict).comp move
  have good := Z.uncut L.pair.uncut
  have f : ∀ᶠ x in Z.result.sourceFilter, DifferentiableAt ℝ L.physical x := by
    filter_upwards [move.eventually U.argument.smooth, good.source_inside] with x h hx
    exact h.differentiableAt.comp x (L.complete.analytic x hx).differentiableAt
  have cont : ∀ᶠ x in Z.result.sourceFilter, ContinuousAt L.complete.map x :=
    good.source_inside.mono fun x hx => (L.complete.analytic x hx).continuousAt
  exact Mark.Pair.column P (W := Z.result) (φ := L.complete.map) held U.old move prior cont
    (good.source_inside.mono fun x hx =>
      (Z.result.position_analytic (P.prior.corrected L Z).member x hx).differentiableAt) f


end Independent

#print axioms Independent.paired_inputs
#print axioms Independent.corrected_read
#print axioms Independent.corrected_previous
#print axioms Independent.corrected_column

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
