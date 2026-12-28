import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdjustment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReturned
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalEntry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalMonomial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalSlope
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalWidth
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
/-! # Reading the signed promoted value after filling the reference -/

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


namespace Terminal.Promotion.Returned

variable {T₀ : Terminal V} {Q : T₀.Promotion} {I : Q.Earlier} {X : Realization I}
  {R} (J : Returned X R)

theorem at_reference (a : ℕ) (valid : J.g.AtPoint (J.ref a)) :
    R.position.before.field.monomial J.μ (J.ref a) =
      X.change.result.field.monomial (Q.μ (E := X.change.result) X.projection) (X.change.result.anchors.point (J.t a)) :=
  (valid.monomial (Q.μ (E := X.change.result) X.projection)).trans
    (congrArg (I.position.before.field.monomial (Q.μ (E := X.change.result) X.projection)) (J.read_reference a))

theorem ordinary (a : ℕ) :
    packetOrdinaryInput (J.ref a) ∘ J.g.ordinary =
      packetOrdinaryInput (X.change.result.anchors.point (J.t a)) := by
  funext j
  have eq := congrFun (J.read_reference a) (Fin.castAdd I.position.before.k j)
  rw [ScheduledPreparedRetention.project, Fin.append_left] at eq
  exact eq

theorem signed (uncut : E.NoCut)
    (bound : ∀ᶠ a in atTop, dist (R.target a) (J.ref a) ≤ 1/2 * J.ρ a) :
    ∀ᶠ a in atTop, (R.position.before.slots (R.paired.slot V.widthSlot)).value (J.ref a) =
      J.r (packetOrdinaryInput (J.ref a)) * R.position.before.field.monomial J.μ (J.ref a) := by
  have on := (J.near uncut bound).tendsto_source R.position.strict
  have signed := Q.calibration X.projection X.copy
  filter_upwards [on.eventually J.reads, on.eventually R.readings, J.strict.tendsto_atTop.eventually signed]
    with a valid reads eq
  refine (reads.self_of_nhds.value V.widthSlot).trans ?_
  rw [J.project_reference, J.clock, J.at_reference a valid.self_of_nhds]
  exact eq.trans (congrArg (fun z => Q.ratio X.projection z *
    X.change.result.field.monomial (Q.μ X.projection) (X.change.result.anchors.point (J.t a))) (J.ordinary a).symm)

theorem relative (floor : V.TransverseFloor) (uncut : E.NoCut)
    (bound : ∀ᶠ a in atTop, dist (R.target a) (J.ref a) ≤ 1/2 * J.ρ a) :
    Tendsto (fun a => R.position.before.field.monomial J.μ (J.ref a) / J.ρ a) atTop (𝓝 1) := by
  have ratio := Q.limit_at X.projection X.strict floor X.copy
  refine (ratio.comp J.strict.tendsto_atTop).congr' ?_
  filter_upwards [((J.near uncut bound).tendsto_source R.position.strict).eventually J.reads] with a valid
  exact congrArg (· / J.ρ a) (J.at_reference a valid.self_of_nhds).symm

end Terminal.Promotion.Returned

#print axioms Terminal.Promotion.Returned.at_reference
#print axioms Terminal.Promotion.Returned.ordinary
#print axioms Terminal.Promotion.Returned.signed
#print axioms Terminal.Promotion.Returned.relative

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
