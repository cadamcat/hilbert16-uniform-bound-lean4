import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.EquationAppend
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedRouteOrdinarySegment
import Hilbert16.CleanRoom.Calculus.PreparedRouteRegularPointJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSolvedLimit
import Hilbert16.CleanRoom.Calculus.RealIndependentJets
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.ImplicitRoots.RealJets
import Hilbert16.LocalElimination.TestLaws
/-! # Finite forward bounds on the selected regular branch -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.ImplicitRoots Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {idx : Fin q → Fin (d + 1)}
  {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx}

private theorem scheduled_regular_step_tracks
    (step : ScheduledPreparedRegularStep (Stage.system Y idx ready reg) Y B)
    {x : ℕ → Space (n + k)} {s : ℕ → ℕ}
    (tracks : Tracks step.regime.point b x s)
    (inside : ∀ᶠ a in atTop, x a ∈ (step.slots 0).core.realDomain) :
    Tracks B.point (Fin.append b u) ((step.scalarMap 0).map ∘ x) (step.clock ∘ s) ∧
      ∀ᶠ a in atTop, (step.scalarMap 0).map (x a) ∈ (Y 0).core.realDomain := by
  refine ⟨⟨step.strict.tendsto_atTop.comp tracks.1, tendsto_pi_nhds.mpr ?_, ?_⟩,
    inside.mono fun a ha => (step.scalarMap 0).admissible (x a) ha⟩
  · intro j
    exact tendsto_of_common_prepared_limit (B := step.regime)
      (g := fun y => packetOrdinaryInput ((step.scalarMap 0).map y) j)
      (fun W => tendsto_pi_nhds.mp (step.solved_limit W) j) x s tracks inside
  · intro ε positive
    filter_upwards [tracks.2.2 ε positive] with a ha i
    have old := ha i
    rw [step.regime_point] at old
    change |realOrdinaryGraphInput (x a) (step.branch.value (x a)) (Fin.natAdd (n+q) i) -
      B.point (step.clock (s a)) (Fin.natAdd (n+q) i)| < ε
    simpa only [realOrdinaryGraphInput, eraseGraphState, packetFreeInput, Fin.append_right] using old

private theorem scheduled_square_jet_at_root
    (step : ScheduledPreparedRegularStep (Stage.system Y idx ready reg) Y B)
    (x : Space (n + k)) (inside : x ∈ (step.slots 0).core.realDomain)
    (order j : ℕ) (hj : j ≤ order) (M : ℝ) (hM : 0 ≤ M)
    (fields : ∀ i, ‖iteratedFDeriv ℝ j (Y (idx i)).value ((step.scalarMap 0).map x)‖ ≤ M) :
    ‖iteratedFDeriv ℝ j step.room.problem.equation (Fin.append x (step.branch.value x))‖ ≤
      M * (‖squareRealProjection n k q‖ + 1) ^ order := by
  let L := squareRealProjection n k q
  let z := Fin.append x (step.branch.value x)
  have projection : L z = (step.scalarMap 0).map x := squareRealProjection_append _ _
  have rootRoom : L z ∈ (Y 0).core.realDomain := by
    rw [projection]
    exact (step.scalarMap 0).admissible x inside
  have actualRoom := (step.pulled 0).room inside
  have sourceRoom := step.graph.source_room x actualRoom.1 actualRoom.2
  have analytic := step.room.problem.analytic _ (branch_mem_ambient step.room.problem step.branch sourceRoom)
  have each (i : Fin q) :
      ‖iteratedFDeriv ℝ j (fun z => step.room.problem.equation z i) z‖ ≤ M * ‖L‖ ^ j := by
    have read : (fun z => step.room.problem.equation z i) =ᶠ[𝓝 z] (Y (idx i)).value ∘ L := by
      filter_upwards [L.continuous.continuousAt.eventually_mem ((Y 0).core.realDomain_open.mem_nhds rootRoom)]
        with y hy
      let a : Space (n + k) := fun s => y (Fin.castAdd q s)
      let v : Space q := fun s => y (Fin.natAdd (n + k) s)
      have split : Fin.append a v = y := by
        funext s
        refine Fin.addCases (fun r => ?_) (fun r => ?_) s <;> simp [a, v]
      rw [← split] at hy ⊢
      change squareRealProjection n k q (Fin.append a v) ∈ (Y 0).core.realDomain at hy
      rw [squareRealProjection_append] at hy
      change step.room.problem.equation (Fin.append a v) i = (Y (idx i)).value (L (Fin.append a v))
      rw [step.room.actual_equation, RealSquarePacketSystem.equation_append, Stage.equation_value Y idx ready reg i _ hy]
      exact congrArg (Y (idx i)).value (squareRealProjection_append a v).symm
    have room := (ready.2.2.2 (idx i)).symm.subset rootRoom
    have smooth : ContDiffOn ℝ j (Y (idx i)).value (Y (idx i)).core.realDomain :=
      fun z hz => ((Y (idx i)).analytic z hz).contDiffAt.contDiffWithinAt
    rw [(read.iteratedFDeriv ℝ j).eq_of_nhds,
      iteratedFDeriv_compLinear_on_open L (Y (idx i)).core.realDomain_open room smooth]
    have compositionBound := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ j (Y (idx i)).value (L z)) (fun _ : Fin j => L)
    refine compositionBound.trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (by rw [projection]; exact fields i) (pow_nonneg (norm_nonneg L) _)
  have cap : ‖L‖ ^ j ≤ (‖L‖ + 1) ^ order :=
    (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith [norm_nonneg L]) hj)
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  let projection := (ContinuousLinearMap.proj i : Space q →L[ℝ] ℝ)
  have jet := projection.iteratedFDeriv_comp_left (f := step.room.problem.equation) (x := z)
    (i := j) analytic.contDiffAt le_rfl
  have entry : iteratedFDeriv ℝ j step.room.problem.equation z v i =
      iteratedFDeriv ℝ j (fun z => step.room.problem.equation z i) z v := by
    change (iteratedFDeriv ℝ j step.room.problem.equation z v) i =
      iteratedFDeriv ℝ j (projection ∘ step.room.problem.equation) z v
    rw [jet]
    rfl
  rw [entry]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (fun z => step.room.problem.equation z i) z‖ * ∏ i, ‖v i‖ :=
      (iteratedFDeriv ℝ j (fun z => step.room.problem.equation z i) z).le_opNorm v
    _ ≤ (M * ‖L‖ ^ j) * ∏ i, ‖v i‖ :=
      mul_le_mul_of_nonneg_right (each i) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap hM)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- The selected regular branch has a single bound for its finite
ordinary derivatives along every tracked sequence. The actual read of
the old positive equations pays the equation derivatives at the branch
points. Source: `04-calculus.tex:197–205,675–687,943–967`; `05-elimination.tex:319–329,439–489`. -/
theorem scheduled_regular_branch_uniform_jets
    (step : ScheduledPreparedRegularStep (Stage.system Y idx ready reg) Y B)
    (order : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (input : ℕ → Space (n + k)) (clock : ℕ → ℕ),
      Tracks step.regime.point b input clock →
      (∀ᶠ a in atTop, input a ∈ (step.slots 0).core.realDomain) →
      ∀ᶠ a in atTop, ∀ j, 1 ≤ j → j ≤ order → ‖iteratedFDeriv ℝ j step.branch.value (input a)‖ ≤ C := by
  have selected (i : Fin q) := selected_positive_uniform_segment (B := B) (ready.1 (idx i))
    (ready.2.2.1 (idx i)) (fun _ _ => rfl) (ready.2.1 (idx i)) [] order
  choose M Mpos segment using selected
  let C₀ := ∑ i, M i
  have nonneg : 0 ≤ C₀ := Finset.sum_nonneg fun i _ => (Mpos i).le
  let loss := (‖squareRealProjection n k q‖ + 1) ^ order
  obtain ⟨C, hC, root⟩ := prepared_real_root_point_jets step.room.problem step.branch order
    (C₀ * loss) (mul_nonneg nonneg (by dsimp [loss]; positivity))
  refine ⟨C, hC, fun input clock tracked inside => ?_⟩
  obtain ⟨oldTrack, oldRoom⟩ := scheduled_regular_step_tracks step tracked inside
  let x := (step.scalarMap 0).map ∘ input
  have small : Tendsto (fun a => x a - x a) atTop (𝓝 0) := by simp
  have onRoot (i : Fin q) : ∀ᶠ a in atTop, ∀ j ≤ order,
      ‖iteratedFDeriv ℝ j (Y (idx i)).value (x a)‖ ≤ C₀ := by
    refine (segment i x x (step.clock ∘ clock) oldTrack oldRoom (Eventually.of_forall fun _ _ => rfl) small).mono ?_
    intro a ha j hj
    exact ((ha _ (left_mem_segment ℝ _ _)).2.2.2 j hj).trans
      (Finset.single_le_sum (f := M) (fun i _ => (Mpos i).le) (Finset.mem_univ _))
  filter_upwards [inside, Filter.eventually_all.mpr onRoot] with a ha bounds
  have inGraph := (step.pulled 0).room ha
  exact root (input a) (step.graph.source_room _ inGraph.1 inGraph.2)
    (fun j _ hj => scheduled_square_jet_at_root step (input a) ha order j hj C₀ nonneg (fun i => bounds i j hj))

#print axioms scheduled_regular_branch_uniform_jets

end Hilbert16.CleanRoom.Route
