import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterAdvance
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterHit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterIterated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDisplacement
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredMotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenExtension
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFollowReference
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Threshold
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.FlagSequences.ExponentTransport
/-! # An earlier active equation on the terminal independent product -/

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


namespace Terminal

open private before_uncut from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterHit

/-- The selected position of an older equation in the independent
history immediately before the pending lower solve.
Source: `05-elimination.tex:233–269,653–673,870–884,984–1016`. -/
structure Parent (T₀ : Terminal V) (Q : V'.Past H.endpoint) (β : Space m) where
  prior : Mark V' T₀.mark.position.before
  paid : prior.Paid (extendScaleCoefficient T₀.mark.paired.node β)
  read : ∀ᶠ x in T₀.mark.position.before.sourceFilter, prior.input =ᶠ[𝓝 x]
    Q.mark.input ∘ T₀.mark.paired.project
  floor : V.width.value = V'.width.value ∘ Q.clock ∘ V.line.clock
  high : 1 < p
  small : FloorNegligible V.width V.line.transverse

variable (T₀ : Terminal V) (Q : V'.Past H.endpoint) {β : Space m}

theorem parent (formation : ScheduledPreparedFormationOn source) (old : H.endpoint.NoCut)
    (paid : Q.mark.Paid β) (floor : V.width.value = V'.width.value ∘ Q.clock ∘ V.line.clock)
    (high : 1 < p) (small : FloorNegligible V.width V.line.transverse) :
    Nonempty (T₀.Parent Q β) := by
  obtain ⟨M, eq, price⟩ := Q.mark.advance (C.before_extension (β := β)) paid (γ := β) HEq.rfl
  obtain ⟨Z, read, costs⟩ := M.iterated_retest formation (before_uncut (C := C) old) T₀.mark.history
  rw [eq] at read
  exact ⟨Z, costs β price, read, floor, high, small⟩

namespace Parent

variable {T₀ Q} (S : T₀.Parent Q β)

abbrev mark := S.prior.behind T₀.mark.member

def projected := S.prior.position.input ∘ T₀.physical

theorem near : S.mark.position.before.NearSamples S.mark.position.index S.projected := by
  have good := T₀.last.chain.earlier_uncut T₀.uncut T₀.mark.position T₀.mark.member
  exact (T₀.mark.position.before.chain.suffix_balls good _ S.prior.member).map_near
    T₀.near_physical T₀.mark.position.strict

theorem error : FloorNegligible (alongFloor V.width T₀.clock T₀.strict)
    (fun a => S.projected a - S.prior.position.input (T₀.mark.position.input (T₀.last.anchors.point a))) := by
  have good := T₀.last.chain.earlier_uncut T₀.uncut _ T₀.mark.member
  have old := (T₀.last.chain.suffix_balls T₀.uncut _ T₀.mark.member).near_samples
  exact scheduled_negligible_prefix good T₀.mark.position.strict T₀.near_physical old
    (T₀.physical_error S.high S.small) S.prior.member

theorem meet : ∀ᶠ a in atTop, S.mark.paired.project (S.projected a) =
    V'.line.center (Q.clock (V.line.clock (T₀.clock a))) := by
  filter_upwards [(T₀.near_physical.tendsto_source T₀.mark.position.strict).eventually S.read] with a on
  refine on.self_of_nhds.trans ?_
  have eq : T₀.mark.paired.project (T₀.physical a) = B.point (V.line.clock (T₀.clock a)) :=
    (T₀.project_physical a).trans ((V.line_hit _).symm.trans (V.line.actual _))
  exact (congrArg Q.mark.input eq).trans (Q.center _)

end Parent
end Terminal

#print axioms Terminal.parent
#print axioms Terminal.Parent.mark
#print axioms Terminal.Parent.projected
#print axioms Terminal.Parent.near
#print axioms Terminal.Parent.error
#print axioms Terminal.Parent.meet

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
