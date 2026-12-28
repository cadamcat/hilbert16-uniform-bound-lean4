import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedParent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedPosition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPositionEquality
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
/-! # The same inserted row at two nested earlier equations -/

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


namespace Terminal.Parent

variable {T₀ : Terminal V} {Q : V'.Past H.endpoint} {β : Space m} (S : T₀.Parent Q β)

variable {D : S.terminal.Supply} (I : S.terminal.Occurrence D) (K : T₀.Occurrence (S.lower D))

theorem same_insertion : K.paired.sameInsertion I.paired :=
  ⟨I.matched.1.trans K.matched.1.symm, I.matched.2.1.trans K.matched.2.1.symm,
    I.matched.2.2.1, I.matched.2.2.2.trans K.matched.2.2.2.symm⟩

theorem located (top : I.Aligned) (lower : K.Aligned)
    (J : S.prior.Insertion K.paired K.parameter) (inside : J.Aligned) :
    I.position = K.position.beneath J.position := by
  apply ScheduledPreparedPosition.determined (E := D.chart) I.member
    (D.chart.chain.beneath_mem K.position K.member J.position J.member)
  change I.position.before.path.length + D.base.result.path.length =
    S.prior.position.before.path.length + D.chart.path.length at top
  change K.position.before.path.length + D.base.result.path.length =
    T₀.mark.position.before.path.length + D.chart.path.length at lower
  change J.position.before.path.length + T₀.mark.position.before.path.length =
    S.prior.position.before.path.length + K.position.before.path.length at inside
  change I.position.before.path.length = J.position.before.path.length
  omega

set_option maxHeartbeats 1300000 in
/-- The selected upper occurrence appears inside the lower
independent equation. It uses precisely its own paired history
and its own parameter, independent of the lower solve.
Source: `05-elimination.tex:233–269,653–673,870–884,984–1016`. -/
theorem nested (formation : ScheduledPreparedFormationOn source) (top : I.Aligned) (lower : K.Aligned) :
    ∃ (f : Space (K.position.before.n+K.position.before.k) →
      Space (I.position.before.n+I.position.before.k)) (s : ℕ → ℕ) (hs : StrictMono s),
      let q : ScheduledPreparedPosition source (K.position.before.n+K.position.before.k) :=
        ⟨I.position.before, I.position.instruction, f, s, hs⟩
      q ∈ K.position.before.path ∧
      (∀ᶠ x in K.position.before.sourceFilter, ∀ᶠ y in 𝓝 x,
        I.paired.project (f y) = S.prior.position.input (K.paired.project y)) ∧
      ∀ γ : Space T₀.mark.position.before.m, S.prior.Paid γ →
        ChargedSince K.position.before (q.before.path.length+1) (extendScaleCoefficient K.paired.node γ) := by
  have ok := T₀.last.chain.earlier_uncut T₀.uncut _ T₀.mark.member
  have whole := K.deep.chronological K.same K.matched.2.2.1
  obtain ⟨J, aligned⟩ := S.prior.aligned_insertion (whole.leading formation) ok K.extra
  have ins := S.same_insertion I K
  have pairs : J.paired.sameInsertion I.paired :=
    ⟨ins.1.trans J.matched.1.symm, ins.2.1.trans J.matched.2.1.symm, ins.2.2.1,
      ins.2.2.2.trans J.matched.2.2.2.symm⟩
  obtain ⟨f, s, hs, member, read, len⟩ := scheduled_nested_input (D := D.chart)
    K.position J.position I.position J.member (S.located I K top lower J aligned)
    J.paired I.paired J.matched.2.2.1 pairs
  refine ⟨f, s, hs, member, ?_, ?_⟩
  · filter_upwards [J.germ] with x on
    exact on.mono fun y eq => (read y).trans eq
  · intro γ paid
    change ChargedSince K.position.before (I.position.before.path.length+1) _
    rw [len]
    exact J.costs γ paid


end Terminal.Parent

#print axioms Terminal.Parent.same_insertion
#print axioms Terminal.Parent.located
#print axioms Terminal.Parent.nested

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
