import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDisplacedRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveEntry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebaseFamilies
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Transporting the promotion to the retained terminal equation -/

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

open Hilbert16.FlagSequences


namespace Terminal.Promotion

variable {T₀ : Terminal V} (Q : T₀.Promotion)

abbrev endpoint := Q.actual.result
abbrev position := T₀.mark.atCorrection Q.base
abbrev retention := Q.paired.corrected Q.base Q.actual
abbrev Earlier := Q.position.Insertion Q.retention Q.parameter

theorem uncut : Q.endpoint.NoCut :=
  Q.matched.noCut (Q.base.uncut T₀.uncut)

theorem graphRecipe : Q.endpoint.GraphRecipe :=
  Q.matched.graphRecipe (Q.base.graph T₀.graph)

theorem family (all : ScheduledRebaseFamilies source) : ScheduledRetestFamily Q.endpoint :=
  all (Q.start.of_initial (Y := Q.endpoint) (Q.actual.initial.trans Q.initial))

theorem input_clock : Q.endpoint.chain.index = T₀.last.chain.index ∘ Q.base.index :=
  (funext Q.hit.clock).trans Q.base.clock

theorem input_samples (a : ℕ) :
    Q.retention.project (Q.endpoint.anchors.point a) = T₀.last.anchors.point (Q.base.index a) :=
  (Q.hit.hit a).trans (Q.kept a)

theorem dimension : Q.endpoint.n + Q.endpoint.k = T₀.last.n + T₀.last.k + 1 := by
  have kept : T₀.last.n ≤ Q.chart.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding Q.paired.ordinary
  have before : Q.change.result.n ≤ Q.extension.result.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding Q.extension.paired.ordinary
  have count : Q.change.result.k = T₀.last.k :=
    (scheduled_suffix_free T₀.mark.member).1.symm
  have free : Q.chart.k = Q.extension.result.k := Q.chart.chain.initial_signature.2.1.symm.trans
    ((congrArg ScheduledPreparedEndpoint.k Q.initial).trans Q.extension.result.chain.initial_signature.2.1)
  have size := Q.same.2.2.2
  have one := Q.extension.balance
  change Q.chart.n + Q.chart.k = _
  omega

theorem earlier : Nonempty Q.Earlier :=
  Q.position.insertion Q.matched (Q.base.uncut T₀.uncut) Q.extra

variable {Q} (I : Q.Earlier)

theorem previous_entry (x : Space (Q.endpoint.n+Q.endpoint.k)) (hx : x ∈ Q.endpoint.field.core.realDomain) :
    I.position.input x I.parameter = x Q.parameter :=
  scheduled_passive_entry Q.matched Q.graphRecipe Q.extra I.member I.name x hx

theorem previous_tangent (x : Space (Q.endpoint.n+Q.endpoint.k)) (hx : x ∈ Q.endpoint.field.core.realDomain)
    (v : Space (Q.endpoint.n+Q.endpoint.k)) :
    fderiv ℝ I.position.input x v I.parameter = v Q.parameter :=
  scheduled_passive_derivative Q.matched Q.graphRecipe Q.extra I.member I.name x hx v

theorem calibrated_value (a : ℕ) :
    I.position.input (Q.endpoint.anchors.point a) I.parameter =
      Q.extension.result.anchors.point (Q.clock (Q.actual.index a)) Q.replacement :=
  (previous_entry I _ (Q.endpoint.anchors.admissible a)).trans (Q.parameterValue a)

theorem calibrated_inputs : ∀ᶠ a in atTop,
    I.paired.project (I.position.input (Q.endpoint.anchors.point a)) =
      T₀.mark.position.input (T₀.last.anchors.point (Q.base.index a)) := by
  filter_upwards [(Q.endpoint.near_self.tendsto_source strictMono_id).eventually I.germ] with a h
  exact h.self_of_nhds.trans (congrArg T₀.mark.position.input (Q.input_samples a))

end Terminal.Promotion

#print axioms Terminal.Promotion.uncut
#print axioms Terminal.Promotion.graphRecipe
#print axioms Terminal.Promotion.family
#print axioms Terminal.Promotion.input_clock
#print axioms Terminal.Promotion.input_samples
#print axioms Terminal.Promotion.dimension
#print axioms Terminal.Promotion.earlier
#print axioms Terminal.Promotion.previous_entry
#print axioms Terminal.Promotion.previous_tangent
#print axioms Terminal.Promotion.calibrated_value
#print axioms Terminal.Promotion.calibrated_inputs

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
