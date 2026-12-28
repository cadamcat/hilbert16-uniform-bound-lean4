import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonCoordinates
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonParameter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonPull
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalEntry
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The physical reference at the corresponding retested equation -/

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

variable {T₀ : Terminal V} {Q : T₀.Promotion} (I : Q.Earlier)

theorem corresponding : Q.extension.paired.sameInsertion I.paired := by
  refine ⟨?_, ?_, I.matched.2.2.1, ?_⟩
  · exact I.matched.1.trans Q.same.1.symm
  · exact I.matched.2.1.trans Q.same.2.1.symm
  · exact I.matched.2.2.2.trans Q.same.2.2.2.symm

def common : ScheduledSameChart Q.extension.result I.position.before := by
  obtain ⟨_, _, _, _, start, _⟩ := Q.endpoint.chain.suffix_map _ I.member
  refine ⟨start.trans (Q.actual.initial.trans Q.initial), ?_⟩
  have ord : Q.change.result.n ≤ Q.extension.result.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding Q.extension.paired.ordinary
  have n₀ : Q.change.result.n ≤ I.position.before.n := by
    change Q.position.position.before.n ≤ I.position.before.n
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding I.paired.ordinary
  have size : I.position.before.n - Q.change.result.n =
      Q.extension.result.n - Q.change.result.n := (corresponding I).2.2.2
  omega

theorem same_parameter : (common I).position Q.replacement = I.parameter := by
  have name : ScheduledSameInput Q.extension.result Q.endpoint Q.replacement Q.parameter := Q.names
  exact (common I).same (name.trans I.name)

def reference (a : ℕ) :=
  (common I).reverse.input (Q.extension.result.anchors.point (Q.clock (Q.actual.index a)))

theorem physical_reference (a : ℕ) :
    I.paired.project (reference I a) = T₀.physical (Q.base.index a) := by
  have eq := (common I).inverse_inputs (Z := Q.change) (r := I.paired)
    Q.extension.history.2.1 (corresponding I)
    (Q.extension.result.anchors.point (Q.clock (Q.actual.index a)))
  refine eq.trans ((Q.extension.samples.hit _).trans ?_)
  rw [Q.points, Q.aligned]
  rfl

theorem parameter_reference (a : ℕ) :
    reference I a I.parameter = I.position.input (Q.endpoint.anchors.point a) I.parameter := by
  have same := congrFun ((common I).recover
    (Q.extension.result.anchors.point (Q.clock (Q.actual.index a)))) Q.replacement
  change reference I a ((common I).position Q.replacement) = _ at same
  rw [same_parameter] at same
  exact same.trans (calibrated_value I a).symm

end Terminal.Promotion

#print axioms Terminal.Promotion.corresponding
#print axioms Terminal.Promotion.common
#print axioms Terminal.Promotion.same_parameter
#print axioms Terminal.Promotion.reference
#print axioms Terminal.Promotion.physical_reference
#print axioms Terminal.Promotion.parameter_reference

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
