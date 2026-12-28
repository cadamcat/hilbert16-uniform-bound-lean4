import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredVisit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledIdentityHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterSquare
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveEntry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixIterated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestIdentity
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Exact records at an immediate deferred exit -/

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


namespace Terminal.Visit

variable {T₀ : Terminal V} {D : T₀.Supply} {I : T₀.Occurrence D} (J : Visit I)

private theorem identity_row (i : Fin (I.position.before.n+I.position.before.k)) :
    (ScheduledPreparedRetention.identity I.position.before).position i = i := by
  induction i using Fin.addCases <;>
    simp only [ScheduledPreparedRetention.position, Fin.addCases_left, Fin.addCases_right] <;> rfl

def records : Records I J.past := by
  let g := ScheduledPreparedRetention.identity I.position.before
  have good := D.chart.chain.earlier_uncut (uncut_chart D) I.position I.member
  refine ⟨J.t, J.strict, rfl, g, ScheduledPreparedRetention.identity_passive _,
    g.source_readings (ScheduledPreparedRetention.identity_sameStage _) good good, ?_, ?_,
    D.parameter, ScheduledWidthProjection.active _ D.extra, .start⟩
  · intro y
    have read : g.project y = y := Fin.append_castAdd_natAdd
    exact (T₀.mark.paired.comp_project I.paired y).trans
      (congrArg (fun z => T₀.mark.paired.project (I.paired.project z)) read.symm)
  · change (ScheduledPreparedRetention.identity I.position.before).position I.parameter ∉ _
    rw [identity_row]
    exact I.fresh (D.base.uncut T₀.uncut) (uncut_chart D)

theorem accurate (a : ℕ) : J.records.Accurate a := by
  refine ⟨0, le_rfl, Eventually.of_forall fun j => ?_⟩
  have read : J.records.g.project (J.past.position.input (J.result.anchors.point j)) =
      I.position.input (D.chart.anchors.point (D.s (J.t j))) := Fin.append_castAdd_natAdd
  rw [read, J.points, zero_mul]
  refine ⟨(dist_self (T₀.center (D.base.index (D.s (J.t j))))).le, dist_le_zero.mpr ?_⟩
  have eq : J.records.g.position I.parameter = I.parameter := identity_row _
  rw [eq]
  exact scheduled_passive_entry D.history (chart_graph D) D.extra I.member I.name _
    (D.chart.anchors.admissible _)

theorem observe_constant {q : ℕ} (S : Rows V q) :
    ∀ᶠ a in atTop, fderiv ℝ (J.past.observe S) (J.result.anchors.point a) (Pi.single D.parameter 1) = 0 ∧
      fderiv ℝ J.past.position.input (J.result.anchors.point a) (Pi.single D.parameter 1) =
        Pi.single (J.records.g.position I.parameter) 1 := by
  have column := I.parameter_derivative D.history (D.base.uncut T₀.uncut) (chart_graph D) D.extra D.size
  have late := (D.chart.near_self.tendsto_source strictMono_id).eventually column
  filter_upwards [(D.strict.comp J.strict).tendsto_atTop.eventually late] with a eq
  have same : J.records.g.position I.parameter = I.parameter := identity_row _
  have actual : fderiv ℝ J.past.position.input (J.result.anchors.point a) (Pi.single D.parameter 1) =
      Pi.single (J.records.g.position I.parameter) 1 := by rw [same]; exact eq
  refine ⟨?_, actual⟩
  rw [← J.past.projected S]
  change coordinateSelector (𝕜 := ℝ) (J.past.paired.position ∘ S.pick)
    (fderiv ℝ J.past.position.input (J.result.anchors.point a) (Pi.single D.parameter 1)) = 0
  rw [actual]
  exact funext fun j => Pi.single_eq_of_ne
    (show J.past.paired.position (S.pick j) ≠ J.records.g.position I.parameter from
      fun h => J.records.fresh ⟨_, h⟩) _

/-- At the unchanged input the response is exact, regardless of
the requested exponent. Source: `05-elimination.tex:636–658,687–705`. -/
theorem derivative {q : ℕ} (S : Rows V q) (a : ℕ) :
    J.past.Response S J.records.ξ (Pi.single (J.records.g.position I.parameter) 1) J.records.ρ a := by
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [J.observe_constant S] with b h
  refine ⟨Pi.single D.parameter 1, (ScheduledWidthProjection.single _ D.extra).1,
    Pi.single_eq_same _ _, h.1, ?_⟩
  intro j _
  rw [h.2, sub_self, norm_zero, one_mul]
  exact (pow_pos (J.records.positive b) _).le

end Terminal.Visit

#print axioms Terminal.Visit.records
#print axioms Terminal.Visit.accurate
#print axioms Terminal.Visit.observe_constant
#print axioms Terminal.Visit.derivative

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
