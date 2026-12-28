import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFollowReference
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedParent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Threshold
import Hilbert16.Retest.PrefixSupport
/-! # A common terminal history for successive pending centers -/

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

def center (a : ℕ) :=
  ScheduledWidthProjection.fill S.mark.paired
    (V'.line.center (Q.clock (V.line.clock (T₀.clock a)))) (S.projected a)

theorem eventual : S.center =ᶠ[atTop] S.projected := by
  filter_upwards [S.meet] with a on
  refine Eq.symm (dist_le_zero.mp ?_)
  exact (ScheduledWidthProjection.fill_dist S.mark.paired _ (S.projected a)).trans
    (dist_le_zero.mpr on)

include S in
theorem same_floor (a : ℕ) :
    V.width.value (T₀.clock a) = V'.width.value (Q.clock (V.line.clock (T₀.clock a))) :=
  congrFun S.floor _

/-- All active decisions are those of the lower terminal
history. Apply the earlier independent projection to its physical
reference, before selecting either a realization or an accuracy.
Source: `05-elimination.tex:636–658,870–884,984–1016`. -/
def terminal : Terminal V' where
  last := T₀.last
  graph := T₀.graph
  uncut := T₀.uncut
  family := T₀.family
  mark := S.mark
  clock := Q.clock ∘ V.line.clock ∘ T₀.clock
  strict := Q.strict.comp (V.line.strict.comp T₀.strict)
  indices := by
    have eq : H.index = V'.ambient.index ∘ Q.clock := Q.indices
    rw [T₀.indices, V.ambient_index, V.lower_clock, V.clock, eq]
    rfl
  center := S.center
  near := by
    intro ε pos
    filter_upwards [S.near ε pos, S.eventual] with a h eq
    exact eq.symm ▸ h
  meet := fun _ => ScheduledWidthProjection.fill_project _ _ _
  error := by
    intro N
    filter_upwards [S.error N, S.eventual] with a h eq
    rw [eq]
    exact h.trans_eq (congrArg (· ^ N) (S.same_floor a))

def lower (D : S.terminal.Supply) : T₀.Supply where
  base := D.base
  kept := D.kept
  chart := D.chart
  paired := D.paired
  history := D.history
  samples := D.samples
  family := D.family
  parameter := D.parameter
  extra := D.extra
  size := D.size
  s := D.s
  strict := D.strict
  factor := D.factor
  positive := D.positive
  exponent := D.exponent
  order := D.order
  ratio := by
    refine D.ratio.congr fun a => ?_
    exact congrArg (fun r => D.chart.field.monomial D.exponent (D.chart.anchors.point (D.s a)) /
      (r / D.factor)) (S.same_floor (D.base.index (D.s a))).symm

theorem cost_eq (D : S.terminal.Supply) :
    cost (T₀ := T₀) (S.lower D) = cost (T₀ := S.terminal) D :=
  funext fun a => congrArg (· / D.factor) (S.same_floor (D.base.index (D.s a)))


end Terminal.Parent

#print axioms Terminal.Parent.eventual
#print axioms Terminal.Parent.same_floor
#print axioms Terminal.Parent.terminal
#print axioms Terminal.Parent.lower
#print axioms Terminal.Parent.cost_eq

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
