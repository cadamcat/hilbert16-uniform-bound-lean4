import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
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
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedRouteGraphMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSolvedInputs
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # Exact hits and scalar readings of scheduled regular graphs -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d q : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {idx : Fin q → Fin (d + 1)}
  {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx}

namespace JointGrowth.LaterWordsDraft.ScheduledPreparedRegularStep

variable (step : ScheduledPreparedRegularStep (Stage.system Y idx ready reg) Y B)

/-- Every retained scalar uses the same branch on the common product. -/
theorem slot_value (j : Fin (d + 1)) (x : Space (n + k)) (hx : x ∈ (step.slots 0).core.realDomain) :
    (step.slots j).value x = (Y j).value ((step.scalarMap 0).map x) :=
  (step.scalarMap j).actual_pullback x ((step.ready.2.2.2 j).symm.subset hx)

/-- The selected graph solves all the actual equations throughout its room.
Source: `04-calculus.tex:197–221,675–687,943–953`. -/
theorem equation_zero (i : Fin q) (x : Space (n + k)) (hx : x ∈ (step.slots 0).core.realDomain) :
    (Y (idx i)).value ((step.scalarMap 0).map x) = 0 := by
  have inside := (step.pulled 0).room hx
  have eq := step.branch.equation x (step.graph.source_room x inside.1 inside.2)
  rw [step.room.actual_equation] at eq
  have read := Stage.equation_value Y idx ready reg i _ ((step.scalarMap 0).admissible x hx)
  exact read.symm.trans (((Stage.system Y idx ready reg).equation_append
    x (step.branch.value x) i).symm.trans (congrFun eq i))

/-- Once a sample is in the uniqueness ball, vanishing on that
sample suffices for an exact hit at its projected input.
Source: `04-calculus.tex:675–687,943–953`, `05-elimination.tex:723–726`. -/
theorem hit_of_zero_on_clock :
    ∀ᶠ a in atTop, (∀ i, (Y (idx i)).value (B.point (step.clock a)) = 0) →
      (step.scalarMap 0).map (step.regime.point a) = B.point (step.clock a) := by
  have conv : Tendsto (fun a => Stage.graphState (B.point a)) atTop (𝓝 u) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [Stage.graphState, Fin.append_right] using
      tendsto_pi_nhds.mp B.ordinary_converges (Fin.natAdd n i)
  have near := conv.eventually (closedBall_mem_nhds u step.room.problem.radius_positive)
  filter_upwards [step.strict.tendsto_atTop.eventually near] with a hn
  intro zero
  have here := (step.pulled 0).room (step.regime.admissible a)
  change realOrdinaryGraphInput (step.regime.point a) (step.branch.value (step.regime.point a)) = _
  rw [step.regime_point] at here ⊢
  exact Stage.graphInput_of_equation_zero (step.graph.source_room _ here.1 here.2)
    hn (B.admissible _) zero

theorem eventually_hit (zero : ∀ᶠ a in atTop, ∀ i, (Y (idx i)).value (B.point a) = 0) :
    ∀ᶠ a in atTop, (step.scalarMap 0).map (step.regime.point a) = B.point (step.clock a) := by
  filter_upwards [step.hit_of_zero_on_clock, step.strict.tendsto_atTop.eventually zero] with a hit vanish
  exact hit vanish

#print axioms slot_value
#print axioms equation_zero
#print axioms hit_of_zero_on_clock
#print axioms eventually_hit

end JointGrowth.LaterWordsDraft.ScheduledPreparedRegularStep

namespace ScheduledPreparedChain

section Store

variable {Z : Fin (d + 1) → RealPacketField Tag F n b} {C : PacketRegimeWitness (Z 0).core}
  (J : ScheduledPreparedChain source free Z C)
  (f : PacketFormula (d + 1) n m k) (valid : Stage.wellFormed Z C f)
  (read : PacketFormula.ScheduledPreparedState.Reading Z C (f.value Z))
  (positive : (read.next.fields read.slot).Positive)

theorem graphRecipe_absorb (graph : J.endpoint.GraphRecipe) :
    (J.absorb f valid read positive).endpoint.GraphRecipe := by
  simp only [ScheduledPreparedEndpoint.GraphRecipe, ScheduledPreparedEndpoint.path, endpoint, path,
    ScheduledPreparedPosition.allSteps_append]
  exact ⟨graph, True.intro⟩

theorem through_absorb (through : J.Through) : (J.absorb f valid read positive).Through := by
  intro a
  change J.rootMap.map (read.storedMap.map (read.storedMap.anchors.point a)) =
    A.point (J.index (read.storedMap.subsequence a))
  rw [read.storedMap.exact_hit]
  exact through _

theorem graphRecipe_subsequence (s : ℕ → ℕ) (strict : StrictMono s) (graph : J.endpoint.GraphRecipe) :
    (J.subsequence s strict).endpoint.GraphRecipe := by
  simp only [ScheduledPreparedEndpoint.GraphRecipe, ScheduledPreparedEndpoint.path, endpoint, path,
    ScheduledPreparedPosition.allSteps_append]
  exact ⟨graph, True.intro⟩

/-- An exact scheduled calculation of the right dimension with zero
formal data gives the required chart through the original samples.
Source: `05-elimination.tex:623–626,687–690`. -/
def exactChart (through : J.Through) (dimension : n ≤ n₀)
    (zero : (Z 0).core.tree.array.IsZero) : ExactZeroChart P A where
  Tag := Tag
  scaleCount := m
  freeCount := k
  ordinaryCount := n
  signature := F
  point := b
  field := Z 0
  positive := J.solverReady.2.1 0
  chart := J.anchoredMap through
  ordinary_le := dimension
  zero_data := zero

end Store

variable (H : ScheduledPreparedChain source free Y B)
  (step : ScheduledPreparedRegularStep (Stage.system Y idx ready reg) Y B)

theorem graphRecipe_implicit (graph : H.endpoint.GraphRecipe) :
    (H.implicit idx ready reg step).endpoint.GraphRecipe := by
  simp only [ScheduledPreparedEndpoint.GraphRecipe, ScheduledPreparedEndpoint.path, endpoint, path,
    ScheduledPreparedPosition.allSteps_append]
  exact ⟨graph, True.intro⟩

/-- The selected graph and a tail of its projected samples suffice
for the exact lower-dimensional call.
Source: `05-elimination.tex:618–626,710–726`. -/
theorem through_implicit_tail (through : H.Through)
    (zero : ∀ᶠ a in atTop, ∀ i, (Y (idx i)).value (B.point a) = 0) :
    ∃ (s : ℕ → ℕ) (strict : StrictMono s),
      ((H.implicit idx ready reg step).subsequence s strict).Through ∧
      ∀ a, (step.scalarMap 0).map (step.regime.point (s a)) = B.point (step.clock (s a)) := by
  obtain ⟨N, tail⟩ := eventually_atTop.mp (step.eventually_hit zero)
  let s (a : ℕ) := a + N
  refine ⟨s, fun _ _ hab => Nat.add_lt_add_right hab _, ?_, fun a => tail (s a) (Nat.le_add_left _ _)⟩
  intro a
  change H.rootMap.map ((step.scalarMap 0).map (step.regime.point (s a))) =
    A.point (H.index (step.clock (s a)))
  rw [tail (s a) (Nat.le_add_left _ _)]
  exact through _

#print axioms graphRecipe_absorb
#print axioms through_absorb
#print axioms graphRecipe_subsequence
#print axioms exactChart
#print axioms graphRecipe_implicit
#print axioms through_implicit_tail

end ScheduledPreparedChain
end Hilbert16.CleanRoom
