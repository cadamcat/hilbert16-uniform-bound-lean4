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
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRepresents
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledIdentityHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixIterated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleEquation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # The unchanged active chart at the realized floor -/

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


namespace Terminal

variable {T₀ : Terminal V} {D : T₀.Supply} (I : T₀.Occurrence D)

theorem chart_graph (D : T₀.Supply) : D.chart.GraphRecipe := D.history.graphRecipe (D.base.graph T₀.graph)

theorem uncut_chart (D : T₀.Supply) : D.chart.NoCut := D.history.noCut (D.base.uncut T₀.uncut)

def marked (I : T₀.Occurrence D) : Mark V D.chart :=
  I.mark (D.base.uncut T₀.uncut) (uncut_chart D)

theorem marked_projection :
    ∀ᶠ a in atTop, I.paired.project (I.position.input (D.chart.anchors.point a)) =
      T₀.mark.position.input (T₀.last.anchors.point (D.base.index a)) := by
  filter_upwards [(D.chart.near_self.tendsto_source strictMono_id).eventually I.germ] with a ha
  exact ha.self_of_nhds.trans (congrArg T₀.mark.position.input ((D.samples.hit a).trans (D.kept a)))

/-- When all changes are complete, no adjusted record approximation
is needed. Take a final common tail of the passive retest.
Source: `05-elimination.tex:636–658,687–705,984–1016`. -/
structure Visit (I : T₀.Occurrence D) where
  t : ℕ → ℕ
  strict : StrictMono t
  points : ∀ a, I.paired.project (I.position.input (D.chart.anchors.point (D.s (t a)))) =
    T₀.center (D.base.index (D.s (t a)))

theorem visit (exactHit : ∀ a, T₀.center a = T₀.mark.position.input (T₀.last.anchors.point a)) :
    Nonempty (Visit I) := by
  obtain ⟨N, on⟩ := eventually_atTop.mp (D.strict.tendsto_atTop.eventually (marked_projection I))
  refine ⟨⟨fun a => a + N, fun _ _ h => Nat.add_lt_add_right h _, fun a => ?_⟩⟩
  exact (on (a+N) (Nat.le_add_left _ _)).trans (exactHit _).symm

namespace Visit

variable {I} (J : Visit I)

abbrev result := D.chart.selectAnchors (D.s ∘ J.t) (D.strict.comp J.strict)

def past : V.Past J.result := by
  let z : ScheduledPreparedPosition source (D.chart.n+D.chart.k) :=
    ⟨I.position.before, I.position.instruction, I.position.input, I.position.index ∘ (D.s ∘ J.t),
      I.position.strict.comp (D.strict.comp J.strict)⟩
  have mem : z ∈ J.result.path :=
    List.mem_append_left _ (List.mem_map.mpr ⟨_, I.member, rfl⟩)
  have clock : D.chart.chain.index = V.ambient.index ∘ (T₀.clock ∘ D.base.index) :=
    (funext D.samples.clock).trans (D.base.clock.trans (congrArg (· ∘ D.base.index) T₀.indices))
  let M := marked I
  refine ⟨z, mem, M.paired, T₀.clock ∘ D.base.index ∘ D.s ∘ J.t,
    T₀.strict.comp (D.base.strict.comp (D.strict.comp J.strict)), congrArg (· ∘ (D.s ∘ J.t)) clock,
    ?_, M.readings, M.transverse, M.solved, M.passive, M.history⟩
  intro a
  exact (T₀.mark.paired.comp_project I.paired _).trans
    ((congrArg T₀.mark.paired.project (J.points a)).trans (T₀.meet _))

theorem uncut : J.result.NoCut := (selected_moves D.chart (uncut_chart D) _ (D.strict.comp J.strict)).1

theorem graphRecipe : J.result.GraphRecipe :=
  D.chart.chain.graphRecipe_subsequence _ (D.strict.comp J.strict) (chart_graph D)

theorem family : ScheduledRetestFamily J.result := D.family.of_initial rfl

end Visit
end Terminal

#print axioms Terminal.chart_graph
#print axioms Terminal.uncut_chart
#print axioms Terminal.marked_projection
#print axioms Terminal.visit
#print axioms Terminal.Visit.past
#print axioms Terminal.Visit.uncut
#print axioms Terminal.Visit.graphRecipe
#print axioms Terminal.Visit.family

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
