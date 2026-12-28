import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredVisit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedLocation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedParent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedTransport
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveEntry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassivePair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixIterated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdjustment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.FlagSequences.ExponentTransport
/-! # The earlier independent equation on the returned chart -/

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


namespace Terminal.Parent.Location

variable {T₀ : Terminal V} {Q : V'.Past H.endpoint} {β : Space m} {S : T₀.Parent Q β}
    {D : S.terminal.Supply} {I : S.terminal.Occurrence D} {K : T₀.Occurrence (S.lower D)}
    {R} (L : S.Location I K) (J : Records K R)

theorem passive : ScheduledPassivePair K.position.before L.mark.position K.parameter I.parameter := by
  have recipe := (D.chart.chain.suffix_map _ K.member).choose_spec.2.2.2.2 (chart_graph D)
  have whole := K.deep.chronological K.same K.matched.2.2.1
  filter_upwards [L.parameter, (uncut K).source_inside] with x test hx
  exact ⟨scheduled_passive_entry whole recipe K.extra L.passage.member L.passage.name x hx, test⟩

def powers := extendScaleCoefficient J.g.node (extendScaleCoefficient K.paired.node
  (extendScaleCoefficient T₀.mark.paired.node β))

structure Trace where
  prior : Mark V' R.position.before
  g : ScheduledPreparedRetention I.position.before prior.position.before
  history : ScheduledPreparedRetention.Iterated I.position.before g
  names : prior.paired = L.mark.paired.comp g
  read : ∀ᶠ x in R.position.before.sourceFilter, ∀ᶠ y in 𝓝 x,
    g.project (prior.position.input y) = L.input (J.g.project y)
  paid : prior.Paid (powers J)
  held : ScheduledPassivePair R.position.before prior.position
    (J.g.position K.parameter) (g.position I.parameter)

/-- Retain all earlier arguments, including the active records,
when passing from the inserted terminal input to the returned
lower product. Source: `05-elimination.tex:636–673,870–884,936–968`. -/
theorem trace (formation : ScheduledPreparedFormationOn source) : Nonempty (L.Trace J) := by
  have recipe := (D.chart.chain.suffix_map _ K.member).choose_spec.2.2.2.2 (chart_graph D)
  obtain ⟨N, g, history, names, read, costs, held⟩ :=
    L.mark.follow formation (uncut K) recipe J.history L.passive
  exact ⟨⟨N, g, history, names, read, costs _ L.priced, held⟩⟩

namespace Trace

variable {L J} (Z : L.Trace J)

theorem fresh : Z.g.position I.parameter ∉ range Z.prior.paired.position := by
  rw [Z.names]
  exact L.mark.paired.comp_fresh _ L.fresh

theorem earlier :
    ∀ᶠ x in R.position.before.sourceFilter, ∀ᶠ y in 𝓝 x,
      I.paired.project (Z.g.project (Z.prior.position.input y)) =
        S.prior.position.input (K.paired.project (J.g.project y)) := by
  filter_upwards [Z.read, J.history.maps.eventually L.germ] with x hx prev
  filter_upwards [hx, (J.g.project_analytic x).continuousAt.tendsto.eventually prev] with y on before
  exact (congrArg I.paired.project on).trans before

theorem physical :
    ∀ᶠ x in R.position.before.sourceFilter, Z.prior.input =ᶠ[𝓝 x] Q.mark.input ∘ R.paired.project := by
  filter_upwards [Z.read, J.history.maps.eventually L.input_eq] with x hx prev
  filter_upwards [hx, (J.g.project_analytic x).continuousAt.tendsto.eventually prev] with y on before
  change Z.prior.paired.project (Z.prior.position.input y) = Q.mark.input (R.paired.project y)
  rw [Z.names, J.project]
  exact (L.mark.paired.comp_project Z.g _).trans ((congrArg L.mark.paired.project on).trans before)

end Trace

end Terminal.Parent.Location

#print axioms Terminal.Parent.Location.passive
#print axioms Terminal.Parent.Location.trace
#print axioms Terminal.Parent.Location.Trace.fresh
#print axioms Terminal.Parent.Location.Trace.earlier
#print axioms Terminal.Parent.Location.Trace.physical

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
