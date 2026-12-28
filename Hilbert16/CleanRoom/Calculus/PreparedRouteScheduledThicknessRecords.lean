import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredVisit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveEntry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlainSteps
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixIterated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleExits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleInstances
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessSample
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessVisit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledVisitRecords
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The original references on a first-order thickness graph -/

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


namespace Terminal.Visit.Thin

variable {T₀ : Terminal V} {D : T₀.Supply} {I : T₀.Occurrence D}
  {J : Visit I} {w : Fin (J.result.d+1)} {M : ℕ}
  {U : ScheduledThicknessOpening J.result w ((M+1) • D.exponent) 0}
  (L : Thin J U)

open private ScheduledRatioGraph.raised_same from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleCharge

theorem on_input (a : ℕ) :
    L.passage.paired.project (L.past.position.input (L.result.anchors.point a)) =
      J.past.position.input (J.result.anchors.point (L.clock a)) := L.points _

theorem original_entry (a : ℕ) :
    L.past.position.input (L.result.anchors.point a) (L.passage.paired.position I.parameter) =
      D.chart.anchors.point (D.s (J.t (L.clock a))) D.parameter := by
  have eq := congrFun (L.on_input a) I.parameter
  rw [L.passage.paired.project_eq] at eq
  exact eq.trans (scheduled_passive_entry D.history (chart_graph D) D.extra I.member I.name _
    (D.chart.anchors.admissible _))

private theorem comp_position {U W Z : ScheduledPreparedEndpoint source}
    (p : ScheduledPreparedRetention U W) (q : ScheduledPreparedRetention W Z) (j : Fin (U.n+U.k)) :
    q.position (p.position j) = (p.comp q).position j := by
  induction j using Fin.addCases <;> simp only [ScheduledPreparedRetention.position,
    Fin.addCases_left, Fin.addCases_right] <;> rfl

theorem fresh : L.passage.paired.position I.parameter ∉ range L.past.paired.position := by
  rintro ⟨j, eq⟩
  apply I.fresh (D.base.uncut T₀.uncut) (uncut_chart D)
  refine ⟨j, ?_⟩
  change J.past.paired.position j = I.parameter
  refine L.passage.paired.position_injective (Eq.trans ?_ eq)
  exact comp_position J.past.paired L.passage.paired j

def records : Records I L.past := by
  have old := J.result.chain.earlier_uncut J.uncut _ J.past.member
  have good := U.retest.result.chain.earlier_uncut (U.retest.history.noCut J.uncut) _ L.passage.member
  refine ⟨J.t ∘ L.clock, J.strict.comp L.grows, rfl, L.passage.paired, L.passage.matched.2.2.1,
    L.passage.paired.source_readings L.passage.same old good, ?_, L.fresh, L.ξ, L.active,
    (L.passage.deep.chronological L.passage.same L.passage.matched.2.2.1).iterated⟩
  intro y
  exact (J.past.paired.comp_project L.passage.paired y).trans
    (T₀.mark.paired.comp_project I.paired _)

theorem accurate (a : ℕ) : L.records.Accurate a := by
  refine ⟨0, le_rfl, Eventually.of_forall fun j => ?_⟩
  have eq := (congrArg I.paired.project (L.on_input j)).trans (J.points (L.clock j))
  rw [zero_mul]
  exact ⟨dist_le_zero.mpr eq, dist_le_zero.mpr (L.original_entry j)⟩

theorem paid (prior : J.past.PaidIn J.records.ρ) : L.past.PaidIn L.records.ρ := by
  obtain ⟨β, K, old, bound⟩ := prior
  let G := U.ratioGraph
  have eq : HEq (extendScaleCoefficient U.retest.paired.node β) (G.raised U.retest.paired β) :=
    ScheduledRatioGraph.raised_same G.chart.oldNode G.scale G.node _
  refine ⟨G.raised U.retest.paired β, K, ?_, ?_⟩
  · have cost := ((L.passage.costs β old).plain G.plain).plain
      (PlainExtension.select G.result.chain L.t L.strict)
    exact cost.change eq
  · filter_upwards [L.grows.tendsto_atTop.eventually bound] with a on
    exact on.trans_eq (G.raised_samples U.retest.paired U.samples β (L.t a)).symm


end Terminal.Visit.Thin

#print axioms Terminal.Visit.Thin.on_input
#print axioms Terminal.Visit.Thin.original_entry
#print axioms Terminal.Visit.Thin.fresh
#print axioms Terminal.Visit.Thin.records
#print axioms Terminal.Visit.Thin.accurate
#print axioms Terminal.Visit.Thin.paid

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
