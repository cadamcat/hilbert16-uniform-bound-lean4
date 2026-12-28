import Hilbert16.Blueprint.Elimination.PacketCharts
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
import Hilbert16.CleanRoom.Calculus.PreparedRouteForwardJetBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularBranchBounds
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.ImplicitRoots.Contraction
/-! # Derivatives of the independent inputs relative to the regular graph -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {idx : Fin q → Fin (d + 1)}
  {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx}

/-- Adjoining the actual regular branch to the retained independent
inputs gives uniform positive-order derivatives of the prepared pullback.
Source: `04-calculus.tex:675–687,943–967`; `05-elimination.tex:319–329`. -/
theorem scheduled_regular_input_uniform_jets
    (step : ScheduledPreparedRegularStep (Stage.system Y idx ready reg) Y B)
    (order : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (input : ℕ → Space (n + k)) (clock : ℕ → ℕ),
      Tracks step.regime.point b input clock →
      (∀ᶠ a in atTop, input a ∈ (step.slots 0).core.realDomain) →
      ∀ᶠ a in atTop, ∀ j, 1 ≤ j → j ≤ order →
        ‖iteratedFDeriv ℝ j (step.scalarMap 0).map (input a)‖ ≤ C := by
  obtain ⟨C, hC, bounds⟩ := scheduled_regular_branch_uniform_jets step order
  let L := (squareRealProjection n k q).comp (appendL ℝ ℝ (n + k) q)
  let pair (x : Space (n + k)) := (x, step.branch.value x)
  have same : (step.scalarMap 0).map = L ∘ pair := by
    funext x
    change realOrdinaryGraphInput x (step.branch.value x) =
      squareRealProjection n k q (appendL ℝ ℝ (n + k) q (x, step.branch.value x))
    rw [appendL_apply, squareRealProjection_append]
  refine ⟨‖L‖ * (1 + C) + 1, by positivity, fun input clock tracked inside => ?_⟩
  filter_upwards [inside, bounds input clock tracked inside] with a ha jets j jpos jle
  let x := input a
  have guard := (step.pulled 0).room ha
  have hy := step.graph.source_room x guard.1 guard.2
  have rootSmooth : ContDiffAt ℝ j step.branch.value x := (step.branch.analytic _ hy).contDiffAt
  have pairSmooth : ContDiffAt ℝ j pair x := contDiffAt_id.prodMk rootSmooth
  have first : ‖iteratedFDeriv ℝ j id x‖ ≤ 1 := by
    change ‖iteratedFDeriv ℝ j (fun y : Space (n + k) => y) x‖ ≤ 1
    have bound := prepared_affine_positive_jets (ContinuousLinearMap.id ℝ (Space (n + k))) 0 x j jpos
    simpa only [ContinuousLinearMap.id_apply, zero_add] using
      bound.trans (ContinuousLinearMap.norm_id_le (𝕜 := ℝ))
  have second : ‖iteratedFDeriv ℝ j step.branch.value x‖ ≤ C := jets j jpos jle
  have pairBound : ‖iteratedFDeriv ℝ j pair x‖ ≤ 1 + C := by
    rw [show pair = fun y => (id y, step.branch.value y) from rfl,
      iteratedFDeriv_prodMk contDiffAt_id rootSmooth le_rfl]
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro v
    change max ‖iteratedFDeriv ℝ j id x v‖ ‖iteratedFDeriv ℝ j step.branch.value x v‖ ≤ _
    apply max_le
    · exact ((iteratedFDeriv ℝ j id x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (first.trans (le_add_of_nonneg_right hC.le)) (by positivity))
    · exact ((iteratedFDeriv ℝ j step.branch.value x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (second.trans (le_add_of_nonneg_left zero_le_one)) (by positivity))
  rw [same]
  exact (L.norm_iteratedFDeriv_comp_left pairSmooth le_rfl).trans
    ((mul_le_mul_of_nonneg_left pairBound (norm_nonneg _)).trans (le_add_of_nonneg_right zero_le_one))

#print axioms scheduled_regular_input_uniform_jets

end Hilbert16.CleanRoom.Route
