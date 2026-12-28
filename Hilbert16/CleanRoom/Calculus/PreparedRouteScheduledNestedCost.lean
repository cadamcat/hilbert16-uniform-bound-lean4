import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAdjoinedPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAdjoinedReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCarry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterJetClock
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterScaled
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedLocation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedParent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRecords
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedReturn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedTrace
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlainSteps
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixIterated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayJoin
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleExits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseModerate
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
/-! # The price of the earlier equations at the physical sample -/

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

private theorem read_power {E D : ScheduledPreparedEndpoint source} {g : ScheduledPreparedRetention E D}
    {x : Space (D.n+D.k)} (read : g.AtPoint x) (γ : Space E.m) :
    monomialValue D.field (extendScaleCoefficient g.node γ) x =
      monomialValue E.field γ (g.project x) := by
  simp only [monomialValue, extendScaleCoefficient_sum, read.scale]

set_option maxHeartbeats 1000000 in
theorem old_factor :
    ∀ᶠ x in R.position.before.sourceFilter, monomialValue R.position.before.field (powers J) x =
      monomialValue C.center.ambient.endpoint.field β (R.paired.project x) := by
  have good := T₀.last.chain.earlier_uncut T₀.uncut _ T₀.mark.member
  have read := K.paired.source_readings K.same good (uncut K)
  filter_upwards [J.reads, J.history.maps.eventually read,
    ((K.paired.project_source K.same).comp J.history.maps).eventually T₀.mark.readings] with x a b c
  rw [J.project]
  let γ := extendScaleCoefficient T₀.mark.paired.node β
  exact (read_power a.self_of_nhds (extendScaleCoefficient K.paired.node γ)).trans
    ((read_power b.self_of_nhds γ).trans (read_power c.self_of_nhds β))

set_option maxHeartbeats 1400000 in
theorem old_cost :
    ∀ᶠ j in atTop, monomialValue U.prepared.result.field (extendScaleCoefficient U.argument.node (powers J))
      (A₁.replay.complete.map (A₁.correction.result.anchors.point j)) =
      monomialValue H.endpoint.field β (B.point (A₁.atInput j)) := by
  have atSamples := (A₁.replay.corrected_inputs A₁.correction).comp
    (A₁.correction.result.near_self.tendsto_source strictMono_id)
  have old := old_factor (S := S) (K := K) (J := J)
  filter_upwards [atSamples.eventually U.argument.on_monomials,
    ((U.argument.maps.tendsto_source U.argument.strict).comp atSamples).eventually old] with j h g
  exact (h (powers J)).trans (g.trans (A₁.ambient_power β j))

namespace Return

variable {Z G A₁} (W : Z.Return G A₁)

set_option maxHeartbeats 1600000 in
/-- Combine the charges accumulated above and below the
new thickness equation at the actual physical sample. The lower
bound on each older scale was imposed before the realization.
Source: `05-elimination.tex:436–461,636–673,884–898,984–1016`. -/
theorem paid (formation : ScheduledPreparedFormationOn source)
    {M a : ℕ} (scale : U.Scaled J.ρ M)
    (low : ∀ᶠ j in atTop, V'.width.value (Q.clock j) ^ a ≤ monomialValue H.endpoint.field β (B.point j)) :
    W.past.PaidIn W.records.ρ := by
  let σ := J.ρ ∘ A₁.selected
  have past : ∀ᶠ j in atTop, σ j ^ (2*a) ≤
      monomialValue U.prepared.result.field (extendScaleCoefficient U.argument.node (powers J))
        (A₁.replay.complete.map (A₁.correction.result.anchors.point j)) := by
    filter_upwards [A₁.atInput_strict.tendsto_atTop.eventually low,
      old_cost (S := S) (K := K) (J := J) A₁,
      A₁.strict.tendsto_atTop.eventually (J.small.eventually (ge_mem_nhds D.positive))] with j h eq unit
    have le : σ j ^ 2 ≤ V'.width.value (Q.clock (A₁.atInput j)) := by
      rw [sq]
      refine (mul_le_mul_of_nonneg_left unit (J.positive _).le).trans_eq ?_
      change J.ρ (A₁.selected j) * D.factor = V'.width.value (Q.clock (V.line.clock (R.clock (A₁.selected j))))
      rw [J.clock]
      exact (div_mul_cancel₀ _ D.positive.ne').trans (S.same_floor _)
    rw [eq, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) le a).trans h
  have width : ∀ᶠ j in atTop, σ j ^ (2*(M+1)) ≤ monomialValue A₁.replay.result.field
      A₁.replay.pair.width (A₁.correction.result.anchors.point j) :=
    (A₁.scaled_value formation scale).mono fun j h => h.trans_eq (A₁.read j)
  obtain ⟨γ, r, ok, bound⟩ := A₁.replay.join_charges A₁.correction (G.pay _ Z.paid) past width
  refine ⟨γ, r, ok.plain (PlainExtension.select A₁.correction.result.chain W.s W.strict), ?_⟩
  rw [W.cost]
  exact W.strict.tendsto_atTop.eventually bound

end Return

end Terminal.Parent.Location.Trace

#print axioms Terminal.Parent.Location.Trace.old_factor
#print axioms Terminal.Parent.Location.Trace.old_cost
#print axioms Terminal.Parent.Location.Trace.Return.paid

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
