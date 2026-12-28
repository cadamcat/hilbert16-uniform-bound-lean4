import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAdjoinedPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAdjoinedReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFlatUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPendingBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReturn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRootRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTrack
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedLocation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedParent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRecords
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedReturn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedTrace
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayCentralWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Restoring the field estimate at the upper occurrence -/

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


namespace Terminal.Parent.Location.Trace

variable {T₀ : Terminal V} {Q : V'.Past H.endpoint} {β : Space m} {S : T₀.Parent Q β}
    {D : S.terminal.Supply} {I : S.terminal.Occurrence D} {K : T₀.Occurrence (S.lower D)}
    {R} {L : S.Location I K} {J : Records K R}
    {ρ : ℕ → ℝ} {U : R.Independent ρ} {q N t order : ℕ}
    {Y₁ : Rows V q} {X : ScheduledParameterRows E q J.ξ}
    (Z : L.Trace J) (G : U.Paired Z.prior) (A₁ : U.Realized (R.parameterSquare Y₁ X) N order t)

namespace Return

variable {Z G A₁} (W : Z.Return G A₁)


open private ScheduledComparedLift.before from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast

variable {μ : FlagExponent I.position.before.m} {ν : FlagExponent K.position.before.m} {M : ℕ}

theorem projected :
    ∀ᶠ x in W.result.sourceFilter,
      W.records.g.project (W.past.position.input x) =
        Z.g.project (Z.prior.position.input (A₁.replay.physical x)) := by
  filter_upwards [W.moves.eventually (Independent.corrected_read G A₁.replay A₁.correction)] with x read
  exact (Z.g.comp_project G.g _).trans (congrArg Z.g.project read.self_of_nhds)

theorem to_lower : Tendsto A₁.replay.physical W.result.sourceFilter R.position.before.sourceFilter :=
  ((U.argument.maps.tendsto_source U.argument.strict).comp
    (A₁.replay.corrected_inputs A₁.correction)).comp W.moves

set_option maxHeartbeats 1300000 in
theorem width (pos : 0 < μ)
    (same : HEq (exponentCoordinates I.position.before.m μ) (exponentCoordinates K.position.before.m ν))
    {κ : FlagExponent R.position.before.m} (eq : U.width = raiseExponent U.paired.node κ)
    (earlier : ∀ᶠ x in R.position.before.sourceFilter, R.position.before.field.monomial κ x =
      K.position.before.field.monomial ν (J.g.project x) ^ (M+1)) :
    ∀ᶠ x in W.result.sourceFilter,
      A₁.productWidth x = W.past.position.before.field.monomial (raiseExponent W.records.g.node μ)
        (W.past.position.input x) ^ (M+1) := by
  have move := (ScheduledComparedLift.before A₁.correction A₁.replay.pair.uncut).comp W.moves
  have prior := (W.result.chain.suffix_balls W.uncut _ W.past.member).tendsto_source W.past.position.strict
  filter_upwards [move.eventually (A₁.replay.physical_width (U.raised_width eq)),
    W.to_lower.eventually earlier, W.to_lower.eventually (Z.returned_width pos same),
    W.projected, prior.eventually W.records.reads] with x base power prev on read
  refine (A₁.product_width x).trans (base.trans (power.trans (congrArg (· ^ (M+1)) ?_)))
  exact prev.symm.trans ((congrArg (I.position.before.field.monomial μ) on.symm).trans
    (read.self_of_nhds.monomial μ).symm)

set_option maxHeartbeats 1300000 in
theorem flat (formation : ScheduledPreparedFormationOn source) (old : H.endpoint.NoCut)
    (small : ∀ᶠ x in H.endpoint.sourceFilter, |Q.centerSum x| ≤ |(Y i).value x|)
    (pos : 0 < μ)
    (same : HEq (exponentCoordinates I.position.before.m μ) (exponentCoordinates K.position.before.m ν))
    {κ : FlagExponent R.position.before.m} (eq : U.width = raiseExponent U.paired.node κ)
    (earlier : ∀ᶠ x in R.position.before.sourceFilter, R.position.before.field.monomial κ x =
      K.position.before.field.monomial ν (J.g.project x) ^ (M+1))
    (bound : ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in A₁.correction.result.sourceFilter,
      |(Y i).value (A₁.physicalMap x)| ≤ K * A₁.productWidth x ^ p) :
    W.past.Flat (raiseExponent W.records.g.node μ) M :=
  A₁.pending_flat formation old S.high.le Q W.s W.strict W.past small
    (W.read.mono fun _ eq => eq.self_of_nhds) (W.width pos same eq earlier) bound

end Return

end Terminal.Parent.Location.Trace

#print axioms Terminal.Parent.Location.Trace.Return.projected
#print axioms Terminal.Parent.Location.Trace.Return.to_lower
#print axioms Terminal.Parent.Location.Trace.Return.width
#print axioms Terminal.Parent.Location.Trace.Return.flat

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
