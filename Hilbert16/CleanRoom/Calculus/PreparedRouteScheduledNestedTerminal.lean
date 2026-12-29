import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedParent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
/-! # A common terminal history for successive pending centers -/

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

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
