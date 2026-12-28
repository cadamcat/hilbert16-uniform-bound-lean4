import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.EquationAppend
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteFrozenLimit
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The real regular root along the prepared clock -/

set_option autoImplicit false

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft.ScheduledPreparedRegularStep

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}
  {idx : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx}
  (step : ScheduledPreparedRegularStep (Stage.system Y idx ready reg) Y B)

private theorem equation_tends_at_frozen
    (ready : Stage.SolverReady Y) (reg : Stage.Regular Y idx) (W : PacketRegimeWitness (Y 0).core)
    {x : ℕ → Space ((n + q) + k)}
    (ordinary : Tendsto (fun a => packetOrdinaryInput (x a)) atTop (𝓝 (Fin.append b u)))
    (free : ∀ a, packetFreeInput (x a) = packetFreeInput (W.point a)) (i : Fin q) :
    Tendsto (fun a => (Y (idx i)).value (x a)) atTop (𝓝 0) := by
  obtain ⟨L⟩ := limit_of_positive (Y (idx i)) (ready.1 (idx i)) (ready.2.1 (idx i))
  have limit := Hilbert16.CleanRoom.OrdinaryPacketLimit.tendsto_of_frozen
    (A := W) L (ready.2.2.1 (idx i)) (fun _ _ => rfl)
    x id strictMono_id ordinary free
  have germ : Germ.value (((Y (idx i)).core.tree.array true).coeff 0 : Germ (𝓝 (Fin.append b u)) ℂ) = 0 := by
    rw [← reg.choose_spec.choose_spec.1 i true]
    change ((reg.choose (Fin.append b u) i : ℝ) : ℂ) = 0
    rw [reg.choose_spec.choose_spec.2.1]
    simp
  have atBase : L.value (Fin.append b u) = 0 := by
    apply Complex.ofReal_injective
    have read := congrArg (fun c : ComplexOrdinaryGerm (Fin.append b u) => Germ.value c.val)
      (L.zero_coefficient true).symm
    change (L.value (Fin.append b u) : ℂ) = _ at read
    simpa only [germ, Complex.ofReal_zero] using read
  rwa [atBase] at limit

/-- At the original unknown the equation residual of the actual
prepared regular system tends to zero. The contraction bound therefore
places the selected root in any prescribed neighborhood of that unknown.
Source: `04-calculus.tex:561–586,675–687,943–953`; `05-elimination.tex:319–332,528–567`. -/
theorem root_tends (W : PacketRegimeWitness (Y 0).core) {y : ℕ → Space (n + k)}
    (inside : ∀ᶠ a in atTop, y a ∈ step.room.problem.sourceDomain)
    (ordinary : Tendsto (fun a => packetOrdinaryInput (y a)) atTop (𝓝 b))
    (free : ∀ a, packetFreeInput (y a) = packetFreeInput (W.point a)) :
    Tendsto (fun a => step.branch.value (y a)) atTop (𝓝 u) := by
  let x a := realOrdinaryGraphInput (y a) u
  have xOrdinary : Tendsto (fun a => packetOrdinaryInput (x a)) atTop (𝓝 (Fin.append b u)) := by
    have join : Continuous fun v : Space n => (Fin.append v u : Space (n + q)) :=
      (Fin.appendIsometry (α := ℝ) n q).continuous.comp (continuous_id.prodMk continuous_const)
    have same : (fun a => packetOrdinaryInput (x a)) =
        fun a => Fin.append (packetOrdinaryInput (y a)) u := by
      funext a j
      simp only [x, realOrdinaryGraphInput, packetOrdinaryInput, Fin.append_left]
    rw [same]
    exact (join.tendsto b).comp ordinary
  have xFree (a : ℕ) : packetFreeInput (x a) = packetFreeInput (W.point a) := by
    funext j
    simpa only [x, realOrdinaryGraphInput, packetFreeInput, Fin.append_right] using congrFun (free a) j
  have residual : Tendsto (fun a => step.room.problem.equation (Fin.append (y a) u)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    refine (equation_tends_at_frozen ready reg W xOrdinary xFree i).congr' ?_
    filter_upwards [inside] with a ha
    have center : u ∈ closedBall u step.room.problem.radius :=
      mem_closedBall_self step.room.problem.radius_positive.le
    have room := step.room.context_room (y a) ha u center
    rw [step.room.actual_equation]
    exact (((Stage.system Y idx ready reg).equation_append (y a) u i).trans
      (Stage.equation_value Y idx ready reg i _ room)).symm
  have small : Tendsto (fun a => 2 * ‖step.room.problem.linearization.symm.toContinuousLinearMap‖ *
      ‖step.room.problem.equation (Fin.append (y a) u)‖) atTop (𝓝 0) := by
    simpa using residual.norm.const_mul (2 * ‖step.room.problem.linearization.symm.toContinuousLinearMap‖)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ small
  filter_upwards [inside] with a ha
  have bound := step.branch.correction (y a) ha
  rw [step.room.root_eq] at bound
  refine bound.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (step.room.problem.linearization.symm.toContinuousLinearMap.le_opNorm _) zero_le_two

#print axioms root_tends

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft.ScheduledPreparedRegularStep
