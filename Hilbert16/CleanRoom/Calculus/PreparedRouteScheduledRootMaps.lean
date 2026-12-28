import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BranchGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootControls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixJetBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTwoMaps
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Hadamard
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveSlotNear
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.PrefixSupport
/-! # The two graph maps at the same independent inputs -/

set_option autoImplicit false

variable [Hilbert16.CleanRoom.ScheduledRecords]

noncomputable section

namespace Hilbert16.CleanRoom.Route.ScheduledRoots

open Filter Set Metric Hilbert16.ImplicitRoots Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T TU TW : Type} {m k n MU KU NU MW KW NW dU dW q : ℕ}
  {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F n b}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {bU : Space NU} {bW : Space NW} {u : Space q}
  {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW u)}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}
  {freeU : Fin k ↪o Fin KU} {freeW : Fin k ↪o Fin KW}
  {HU : ScheduledPreparedChain source freeU YU BU} {HW : ScheduledPreparedChain source freeW YW BW}

variable {idx : Fin q → Fin (dU + 1)} {idxW : Fin q → Fin (dW + 1)}
  {regU : Stage.Regular YU idx} {regW : Stage.Regular YW idxW}

variable (R : ScheduledReplayPair HU.endpoint HW.endpoint)
  (JU : ScheduledPreparedRegularStep (Stage.system YU idx HU.solverReady regU) YU BU)
  (JW : ScheduledPreparedRegularStep (Stage.system YW idxW HW.solverReady regW) YW BW)
  (σ : Fin NU → Fin NW) (keep : ∀ i, R.ordinary i = passiveSigma σ q i)
  (t : ℕ → ℕ) (ht : StrictMono t) (clock : R.clock = JU.clock ∘ t)

private theorem graph_analytic {g : Space (NW+KW) → Space q} {y : Space (NW+KW)}
    (an : AnalyticAt ℝ g y) : AnalyticAt ℝ (fun x => realOrdinaryGraphInput x (g x)) y := by
  have eq : (fun x => realOrdinaryGraphInput x (g x)) =
      (fun x => graphSource NW KW q x + graphUnknown NW KW q (g x)) :=
    funext fun _ => (graphSource_add _ _).symm
  rw [eq]
  exact ((graphSource NW KW q).analyticAt _).add (((graphUnknown NW KW q).analyticAt _).comp an)

/-- The two maps have the same independent free coordinates. Their
positive derivatives are bounded throughout one input neighborhood
for each fixed order. The current width is read on the lifted map.
Source: `05-elimination.tex:319–337,474–506,528–556`. -/
def maps (keep : ∀ i, R.ordinary i = passiveSigma σ q i)
    (t : ℕ → ℕ) (ht : StrictMono t) (clock : R.clock = JU.clock ∘ t) :
    let τ : Fin KU → Fin KW := R.free
    let J := (HW.implicit idxW HW.solverReady regW JW).endpoint
    ScheduledPreparedEndpoint.TwoMaps HW.endpoint J R.width R.width
      (JW.scalarMap 0).map (fun y => realOrdinaryGraphInput y (JU.branch.value (select σ τ y))) := by
  intro τ J
  have controls := branch_controls R JU JW σ keep t ht clock
  have good := uncut HW JW R.uncut
  let g := JU.branch.value ∘ select σ τ
  have regular : ∀ᶠ y in J.sourceFilter, AnalyticAt ℝ JW.branch.value y ∧ AnalyticAt ℝ g y := by
    obtain ⟨_, _, bounds⟩ := controls 1
    filter_upwards [bounds] with y h
    exact ⟨JW.branch.analytic _ h.1, (JU.branch.analytic _ h.2.1).comp ((select σ τ).analyticAt y)⟩
  refine ⟨good, R.positive, JW.clock, JW.strict, sends HW JW R.uncut, ?_, ?_, ?_, ?_, ?_⟩
  · intro x i
    exact Fin.append_right _ _ _
  · intro x i
    exact Fin.append_right _ _ _
  · filter_upwards [good.source_inside] with x hx
    have same : J.field.scale x = (YW 0).scale ((JW.scalarMap 0).map x) :=
      funext fun j => (JW.scalarMap 0).current_scale x hx j
    exact congrArg (fun z : Space MW => Real.exp (-(∑ j, R.width j * z j))) same.symm
  · exact regular.mono fun _ h => ⟨graph_analytic h.1, graph_analytic h.2⟩
  · intro order
    obtain ⟨C, hC, bounds⟩ := controls order
    have forward (f : Space (NW+KW) → Space q)
        (an : ∀ᶠ y in J.sourceFilter, AnalyticAt ℝ f y)
        (bound : ∀ᶠ y in J.sourceFilter, ∀ j, 1 ≤ j → j ≤ order →
          ‖iteratedFDeriv ℝ j f y‖ ≤ C) :
        J.ForwardJets (fun y => realOrdinaryGraphInput y (f y)) order := by
      refine ⟨‖graphSource NW KW q‖ + ‖graphUnknown NW KW q‖ * C + 1, by positivity, ?_⟩
      filter_upwards [an, bound] with y smooth jets j pos le
      refine norm_iteratedFDeriv_pi_le (graph_analytic smooth).contDiffAt (by positivity) fun l => ?_
      exact (graph_map_jets (β := f) smooth.contDiffAt pos l).trans
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (jets j pos le) (norm_nonneg _))).trans
          (le_add_of_nonneg_right zero_le_one))
    exact ⟨forward JW.branch.value (regular.mono fun _ h => h.1)
        (bounds.mono fun _ h j a b => (h.2.2.2 j a b).1),
      forward g (regular.mono fun _ h => h.2) (bounds.mono fun _ h j a b => (h.2.2.2 j a b).2)⟩

#print axioms maps

end Hilbert16.CleanRoom.Route.ScheduledRoots
