import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonParameter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredVisit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedOccurrence
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedParent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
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
import Hilbert16.FlagSequences.ExponentTransport
/-! # Retesting the upper reference inside the lower marked position -/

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

structure Location where
  input : Space (K.position.before.n+K.position.before.k) → Space (I.position.before.n+I.position.before.k)
  index : ℕ → ℕ
  strict : StrictMono index
  member : (⟨I.position.before, I.position.instruction, input, index, strict⟩ :
    ScheduledPreparedPosition source (K.position.before.n+K.position.before.k)) ∈ K.position.before.path
  germ : ∀ᶠ x in K.position.before.sourceFilter, ∀ᶠ y in 𝓝 x,
    I.paired.project (input y) = S.prior.position.input (K.paired.project y)
  charges : ∀ γ : Space T₀.mark.position.before.m, S.prior.Paid γ →
    ChargedSince K.position.before (I.position.before.path.length+1) (extendScaleCoefficient K.paired.node γ)

theorem location (formation : ScheduledPreparedFormationOn source) (top : I.Aligned) (lower : K.Aligned) :
    Nonempty (S.Location I K) := by
  obtain ⟨f, s, hs, mem, read, costs⟩ := S.nested I K formation top lower
  exact ⟨⟨f, s, hs, mem, read, costs⟩⟩

namespace Location

variable {S I K} (L : S.Location I K)

def passage : S.prior.Insertion K.paired K.parameter :=
  ⟨_, L.member, I.paired, I.clock, I.same, S.same_insertion I K, I.action, I.deep,
    L.germ, L.charges, I.parameter, K.name.symm.trans I.name, I.extra⟩

theorem uncut (K : T₀.Occurrence (S.lower D)) : K.position.before.NoCut :=
  D.chart.chain.earlier_uncut (uncut_chart D) K.position K.member

def mark := L.passage.mark (T₀.last.chain.earlier_uncut T₀.uncut _ T₀.mark.member) (uncut K)

theorem fresh : I.parameter ∉ range L.mark.paired.position :=
  L.passage.fresh (T₀.last.chain.earlier_uncut T₀.uncut _ T₀.mark.member) (uncut K)

theorem priced : L.mark.Paid (extendScaleCoefficient K.paired.node
    (extendScaleCoefficient T₀.mark.paired.node β)) :=
  L.charges _ S.paid

theorem input_eq :
    ∀ᶠ x in K.position.before.sourceFilter, L.mark.input =ᶠ[𝓝 x]
      Q.mark.input ∘ T₀.mark.paired.project ∘ K.paired.project := by
  have move := K.paired.project_source K.same
  filter_upwards [L.passage.read (T₀.last.chain.earlier_uncut T₀.uncut _ T₀.mark.member)
    (uncut K), move.eventually S.read] with x first second
  filter_upwards [first, (K.paired.project_analytic x).continuousAt.tendsto.eventually second] with y on before
  exact on.trans before

/-- At the independent earlier argument the parameter is still
passive. Its input derivative is precisely a single column.
Source: `05-elimination.tex:233–269,653–673,936–968`. -/
theorem parameter :
    ∀ᶠ x in K.position.before.sourceFilter,
      fderiv ℝ L.input x (Pi.single K.parameter 1) = Pi.single I.parameter 1 := by
  have whole := K.deep.chronological K.same K.matched.2.2.1
  have recipe := (D.chart.chain.suffix_map _ K.member).choose_spec.2.2.2.2 (chart_graph D)
  exact L.passage.parameter_derivative whole (T₀.last.chain.earlier_uncut T₀.uncut _ T₀.mark.member)
    recipe K.extra (K.size D.size)

end Location

end Terminal.Parent

#print axioms Terminal.Parent.location
#print axioms Terminal.Parent.Location.passage
#print axioms Terminal.Parent.Location.uncut
#print axioms Terminal.Parent.Location.mark
#print axioms Terminal.Parent.Location.fresh
#print axioms Terminal.Parent.Location.priced
#print axioms Terminal.Parent.Location.input_eq
#print axioms Terminal.Parent.Location.parameter

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
