import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFresh
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleDirections
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixAnalytic
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixJetBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRatio
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.PrefixSupport
/-! # The linearized equation of a scalar replacement -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledRatioGraph

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest ContinuousLinearMap

variable {w : Fin (D.d+1)} {ν : FlagExponent D.m} {r : Space D.n → ℝ}
  (G : ScheduledRatioGraph D w ν r)
  (p : ScheduledPreparedRetention E D) (z : Fin E.n)

def slope (x : Space (G.result.n+G.result.k)) : Space (D.n+D.k) →L[ℝ] ℝ :=
  fderiv ℝ (D.slots w).value (G.chart.map x) -
    fderiv ℝ (ScheduledRatio.amplitude D ν r) (G.chart.map x)

theorem slope_zero (form : ScheduledRatio r) {x : Space (G.result.n+G.result.k)}
    (hx : x ∈ G.result.field.core.realDomain) (v : Space (G.result.n+G.result.k)) :
    G.slope x (fderiv ℝ G.chart.map x v) = 0 := by
  obtain ⟨i, hi⟩ := G.position
  have smooth : AnalyticAt ℝ G.chart.map x := G.result.position_analytic hi _ hx
  have inside := G.chart.admissible x hx
  have left := (D.slots w).analytic _ ((D.chain.rawReady.2.2.2 w).symm.subset inside)
  have right := form.amplitude_analytic (D := D) (ν := ν) _ inside
  have eq : (D.slots w).value ∘ G.chart.map =ᶠ[𝓝 x] ScheduledRatio.amplitude D ν r ∘ G.chart.map := by
    filter_upwards [G.result.field.core.realDomain_open.mem_nhds hx] with y hy
    exact G.equation y hy
  have same : fderiv ℝ ((D.slots w).value ∘ G.chart.map) x =
      fderiv ℝ (ScheduledRatio.amplitude D ν r ∘ G.chart.map) x := eq.fderiv_eq
  rw [fderiv_comp _ left.differentiableAt smooth.differentiableAt,
    fderiv_comp _ right.differentiableAt smooth.differentiableAt] at same
  rw [slope, sub_apply, sub_eq_zero]
  exact congrArg (fun L : Space (G.result.n+G.result.k) →L[ℝ] ℝ => L v) same

theorem slope_bounded (form : ScheduledRatio r) (formation : ScheduledPreparedFormationOn source)
    (uncut : D.NoCut) (positive : 0 < ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in G.result.sourceFilter,
      ‖G.slope x‖ ≤ K ∧ D.field.monomial ν (G.chart.map x) ≤ 1 := by
  let read : PacketFormula.ScheduledPreparedState.Reading D.slots D.anchors (D.slots w).value :=
    ⟨PacketFormula.ScheduledPreparedState.initial D.chain.rawReady, w, fun _ _ => rfl⟩
  obtain ⟨C, hC, bounded⟩ := uncut.operand_jets read (D.chain.solverReady.2.1 w) 1
  have small := (uncut.monomial_decay formation positive).1.eventually (ge_mem_nhds zero_lt_one)
  have limit := (form.amplitude_decay formation uncut positive).norm
  rw [norm_zero] at limit
  have unit := limit.eventually (ge_mem_nhds zero_lt_one)
  refine ⟨C+1, by positivity, ?_⟩
  filter_upwards [(G.inputs uncut).eventually bounded, (G.inputs uncut).eventually small,
    (G.inputs uncut).eventually unit] with x h a b
  have bound := h.2 1 le_rfl
  rw [norm_iteratedFDeriv_one] at bound
  exact ⟨(norm_sub_le _ _).trans (add_le_add bound b), a⟩

theorem forward_bounded (uncut : D.NoCut) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in G.result.sourceFilter, ‖fderiv ℝ G.chart.map x‖ ≤ K := by
  obtain ⟨i, hi⟩ := G.position
  obtain ⟨K, hK, bound⟩ := G.result.chain.position_forward_jets (G.uncut uncut) 1 _ hi
  refine ⟨K, hK, ?_⟩
  filter_upwards [bound] with x h
  rw [← norm_iteratedFDeriv_one]
  exact h 1 le_rfl le_rfl

theorem slope_direct {u : Fin (E.d+1)} (G : ScheduledRatioGraph D (p.slot u) ν r)
    {s : ℕ → ℕ} {compare : Fin (E.d+1) → Prop} (same : p.SameStage s compare)
    (old : E.NoCut) (uncut : D.NoCut) {ξ : Fin (D.n+D.k)} (fresh : ξ ∉ range p.position)
    {c : ℝ} (direct : ∀ᶠ x in D.sourceFilter,
      c * D.field.monomial ν x ≤ |fderiv ℝ (ScheduledRatio.amplitude D ν r) x (Pi.single ξ 1)|) :
    ∀ᶠ x in G.result.sourceFilter,
      c * D.field.monomial ν (G.chart.map x) ≤ |G.slope x (Pi.single ξ 1)| := by
  have zero := p.fresh_slot same old uncut fresh u
  filter_upwards [(G.inputs uncut).eventually zero, (G.inputs uncut).eventually direct] with x h h'
  rw [slope, sub_apply, h, zero_sub, abs_neg]
  exact h'

#print axioms slope_zero
#print axioms slope_bounded
#print axioms forward_bounded
#print axioms slope_direct

end Hilbert16.CleanRoom.Route.ScheduledRatioGraph
