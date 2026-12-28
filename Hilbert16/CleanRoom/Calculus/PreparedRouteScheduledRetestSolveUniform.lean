import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSolveLimit
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # A common ordinary ball for the prepared roots -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft.ScheduledPreparedRegularStep

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}
  {idx : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx}
  (step : ScheduledPreparedRegularStep (Stage.system Y idx ready reg) Y B)

/-- Along the selected real free values, the prepared root stays close
to its limiting root on one fixed smaller ordinary ball.
Source: `04-calculus.tex:561–586,675–687,943–953`; `05-elimination.tex:319–332,528–567`. -/
theorem root_uniform (W : PacketRegimeWitness (step.slots 0).core)
    (earlier : PacketRegimeWitness (Y 0).core)
    (frozen : ∀ a, packetFreeInput (W.point a) = packetFreeInput (earlier.point a))
    {ε : ℝ} (positive : 0 < ε) : ∃ r : ℝ, 0 < r ∧ ball b r ⊆ (step.slots 0).core.ordinaryDomain ∧
      ∀ᶠ a in atTop, ∀ t ∈ ball b r,
        step.branch.value (Fin.append t (packetFreeInput (W.point a))) ∈ ball u ε := by
  obtain ⟨ρ, hρ, room⟩ := Metric.mem_nhds_iff.mp
    ((step.slots 0).core.ordinaryDomain_open.mem_nhds (step.slots 0).core.ordinary_contains)
  by_contra missing
  let radius (j : ℕ) : ℝ := min ρ (1 / ((j : ℝ) + 1))
  have pos (j : ℕ) : 0 < radius j := lt_min hρ (by positivity)
  have no (j N : ℕ) : ∃ a ≥ N, ∃ t ∈ ball b (radius j),
      step.branch.value (Fin.append t (packetFreeInput (W.point a))) ∉ ball u ε := by
    by_contra! h
    exact missing ⟨radius j, pos j, (ball_subset_ball (min_le_left _ _)).trans room,
      eventually_atTop.mpr ⟨N, h⟩⟩
  choose a late t close far using no
  let s : ℕ → ℕ := Nat.rec (a 0 0) (fun j old => a (j + 1) (old + 1))
  let demand (j : ℕ) := match j with
    | 0 => 0
    | j + 1 => s j + 1
  have clock (j : ℕ) : s j = a j (demand j) := by cases j <;> rfl
  have grows : StrictMono s := strictMono_nat_of_lt_succ fun j => by
    change s j < a (j + 1) (s j + 1)
    exact (Nat.lt_succ_self _).trans_le (late (j + 1) (s j + 1))
  let o j := t j (demand j)
  let y (j : ℕ) := Fin.append (o j) (packetFreeInput (W.point (s j)))
  have oClose (j : ℕ) : o j ∈ ball b (radius j) := close j (demand j)
  have inSolved (j : ℕ) : y j ∈ (step.slots 0).core.realDomain := by
    have ind := (step.slots 0).core.real_domain_product _ |>.mp (W.admissible (s j))
    apply ((step.slots 0).core.real_domain_product _).mpr
    simpa only [y, Fin.append_left, Fin.append_right, packetFreeInput] using
      And.intro (room ((ball_subset_ball (min_le_left _ _)) (oClose j))) ind.2
  have sourceDomain (j : ℕ) : y j ∈ step.room.problem.sourceDomain := by
    have inRoom := (step.pulled 0).room (inSolved j)
    exact step.graph.source_room (y j) inRoom.1 inRoom.2
  have ordinary : Tendsto (fun j => packetOrdinaryInput (y j)) atTop (𝓝 b) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have same : packetOrdinaryInput (y j) = o j := funext fun _ => Fin.append_left _ _ _
    rw [same, ← dist_eq_norm]
    exact ((mem_ball.mp (oClose j)).trans_le (min_le_right _ _)).le
  have small := step.root_tends (reindex earlier s grows) (Eventually.of_forall sourceDomain) ordinary
    (fun j => by
      change packetFreeInput (y j) = packetFreeInput (earlier.point (s j))
      exact (funext fun _ => Fin.append_right _ _ _).trans (frozen (s j)))
  have contradiction : ∀ᶠ _j : ℕ in atTop, False := by
    filter_upwards [small.eventually (ball_mem_nhds u positive)] with j near
    exact far j (demand j) (mem_ball.mpr (by simpa only [y, o, clock j] using near))
  obtain ⟨N, late⟩ := eventually_atTop.mp contradiction
  exact late N le_rfl

#print axioms root_uniform

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft.ScheduledPreparedRegularStep
