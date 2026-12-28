import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAdjoinedPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAdjoinedReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterHeld
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterJetClock
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterJetMatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReturn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterVariation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredVisit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedLocation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedParent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedReturn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedTrace
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixIterated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayReturn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangentRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
/-! # Composing the earlier position through a completed thickness step -/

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


theorem projection (y : Space (G.prior.position.before.n+G.prior.position.before.k)) :
    G.prior.paired.project y =
      S.terminal.mark.paired.project (I.paired.project ((Z.g.comp G.g).project y)) := by
  rw [G.names, Z.names, Z.g.comp_project]
  refine ((L.mark.paired.comp Z.g).comp_project G.g y).trans ?_
  exact (L.mark.paired.comp_project Z.g _).trans (S.prior.paired.comp_project I.paired _)

theorem fresh : (Z.g.comp G.g).position I.parameter ∉ range G.prior.paired.position := by
  rw [G.names, Z.g.comp_position]
  exact Z.prior.paired.comp_fresh G.g Z.fresh

def records : Records I W.past := by
  have hist := Z.history.trans G.history
  have old := D.chart.chain.earlier_uncut (uncut_chart D) I.position I.member
  refine ⟨J.t ∘ W.clock, J.strict.comp W.grows, ?_, Z.g.comp G.g, hist.passive, hist.readings old,
    projection (Z := Z) (G := G), fresh (Z := Z) (G := G), A₁.parameter, A₁.parameter_active, hist⟩
  change Q.clock ∘ V.line.clock ∘ R.clock ∘ W.clock =
    (Q.clock ∘ V.line.clock ∘ T₀.clock) ∘ D.base.index ∘ D.s ∘ J.t ∘ W.clock
  rw [J.clock]
  rfl

theorem cost : W.records.ρ = J.ρ ∘ W.clock := by
  exact congrArg (· ∘ J.t ∘ W.clock) (S.cost_eq D).symm

theorem cost_le : ∀ᶠ j in atTop, W.records.ρ j ^ 2 ≤ V'.width.value (Q.clock (A₁.atInput (W.s j))) := by
  filter_upwards [W.records.small.eventually (ge_mem_nhds D.positive)] with j low
  rw [sq]
  refine (mul_le_mul_of_nonneg_left low (W.records.positive j).le).trans_eq ?_
  change W.records.ρ j * D.factor = V'.width.value (W.past.clock j)
  rw [W.records.clock]
  exact div_mul_cancel₀ _ D.positive.ne'

set_option maxHeartbeats 1600000 in
theorem observed {d₀ : ℕ} (Y₀ : Rows V' d₀) :
    ∀ᶠ j in atTop, ∀ v, fderiv ℝ (W.past.observe Y₀) (W.result.anchors.point j) v =
      fderiv ℝ (Q.observe Y₀) (H.endpoint.anchors.point (A₁.atInput (W.s j)))
        (fderiv ℝ A₁.physicalMap (W.result.anchors.point j) v) := by
  have germ := (W.result.near_self.tendsto_source strictMono_id).eventually W.read
  have diff := A₁.tends_replay.eventually (Coordinates.back_derivative (R := A₁.replay) R.paired)
  filter_upwards [germ, W.strict.tendsto_atTop.eventually diff] with j eq smooth
  have read : W.past.observe Y₀ =ᶠ[𝓝 (W.result.anchors.point j)] Q.observe Y₀ ∘ A₁.physicalMap :=
    eq.mono fun _ h => congrArg (coordinateSelector (𝕜 := ℝ) Y₀.pick) h
  have hit : A₁.physicalMap (W.result.anchors.point j) = H.endpoint.anchors.point (A₁.atInput (W.s j)) :=
    A₁.atInput_point _
  have ok : DifferentiableAt ℝ (Q.observe Y₀) (A₁.physicalMap (W.result.anchors.point j)) := by
    rw [hit]
    exact Q.observe_smooth Y₀ _
  have moves : DifferentiableAt ℝ A₁.physicalMap (W.result.anchors.point j) := smooth.1
  rw [read.fderiv_eq, fderiv_comp _ ok moves, hit]
  exact fun _ => rfl

end Return

end Terminal.Parent.Location.Trace

#print axioms Terminal.Parent.Location.Trace.Return.projection
#print axioms Terminal.Parent.Location.Trace.Return.fresh
#print axioms Terminal.Parent.Location.Trace.Return.records
#print axioms Terminal.Parent.Location.Trace.Return.cost
#print axioms Terminal.Parent.Location.Trace.Return.cost_le
#print axioms Terminal.Parent.Location.Trace.Return.observed

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
