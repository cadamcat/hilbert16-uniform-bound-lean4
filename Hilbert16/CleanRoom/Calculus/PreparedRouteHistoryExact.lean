import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteGraphMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRegularStep
import Hilbert16.CleanRoom.Calculus.PreparedRouteStore
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # Exact hits in the prepared history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

section Regular

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {later : LaterWordsFamily}

/-- On the selected solve's own clock, eventual old equation zeros are
exact hits of the branch. Source: `04-calculus.tex:675–687,943–953`;
`05-elimination.tex:256–262,319–332`. -/
theorem JointGrowth.LaterWordsDraft.PreparedRegularStep.eventually_hit {idx : Fin q → Fin (d + 1)}
    {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx}
    (step : PreparedRegularStep (@later m n k b) (Stage.system Y idx ready reg) Y B)
    (zero : ∀ᶠ a in atTop, ∀ i, (Y (idx i)).value (B.point a) = 0) :
    ∀ᶠ a in atTop, (step.scalarMap 0).map (step.regime.point a) = B.point (step.clock a) := by
  have conv : Tendsto (fun a => Stage.graphState (B.point a)) atTop (𝓝 u) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [Stage.graphState, Fin.append_right] using
      tendsto_pi_nhds.mp B.ordinary_converges (Fin.natAdd n i)
  have near := conv.eventually (closedBall_mem_nhds u step.room.problem.radius_positive)
  filter_upwards [step.strict.tendsto_atTop.eventually zero, step.strict.tendsto_atTop.eventually near] with a hz hn
  have here := (step.pulled 0).room (step.regime.admissible a)
  change realOrdinaryGraphInput (step.regime.point a) (step.branch.value (step.regime.point a)) = _
  rw [step.regime_point] at here ⊢
  exact Stage.graphInput_of_equation_zero (step.graph.source_room _ here.1 here.2)
    hn (B.admissible _) hz

end Regular

namespace PreparedChain

variable {RootTag Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {P : RealPacketField RootTag F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {later : LaterWordsFamily} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

theorem through_start {X : RealPacketField Tag F n b} {V : PacketRegimeWitness X.core}
    (O : Origin source X V) (initial : free = O.oldFree)
    (prepared : PreparedRawReady (@later m n k b) (fun _ : Fin 1 => X)) :
    (PreparedChain.start O initial prepared).Through :=
  O.hit

theorem through_startRetested {X : RealPacketField Tag F n b}
    (origin : PreparedRetestOrigin P A free X)
    (prepared : PreparedRawReady (@later m n k b) (fun _ : Fin 1 => X)) :
    (PreparedChain.startRetested (source := source) origin prepared).Through :=
  origin.anchorMap.exact_hit

theorem through_absorb (H : PreparedChain later source free Y B) (through : H.Through)
    (prepared : PreparedRawReady (@later m n k b) Y) (f : PacketFormula (d + 1) n m k)
    (valid : Stage.wellFormed Y B f)
    (read : (PacketFormula.PreparedState.initial (A := B) prepared).Reading (f.value Y))
    (positive : (read.next.fields read.slot).Positive) :
    (H.absorb prepared f valid read positive).Through := by
  intro a
  change H.rootMap.map (read.storedMap.map (read.storedMap.anchors.point a)) =
    A.point (H.index (read.storedMap.subsequence a))
  rw [read.storedMap.exact_hit]
  exact through _

theorem through_subsequence (H : PreparedChain later source free Y B) (through : H.Through)
    (sub : ℕ → ℕ) (strict : StrictMono sub) : (H.subsequence sub strict).Through :=
  fun a => through (sub a)

/-- Final transport of an exact history reads the checked natural
dimension bound and the zero array on the selected final field.
Source: `05-elimination.tex:623–626,687–690,1098–1125`. -/
def exactChart (H : PreparedChain later source free Y B) (through : H.Through)
    (dimension : n ≤ n₀) (zero : (Y 0).core.tree.array.IsZero) : ExactZeroChart P A where
  Tag := Tag
  scaleCount := m
  freeCount := k
  ordinaryCount := n
  signature := F
  point := b
  field := Y 0
  positive := H.ready.2 0
  chart := H.anchoredMap through
  ordinary_le := dimension
  zero_data := zero

section Regular

variable {q : ℕ} {u : Space q}
  {Z : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {V : PacketRegimeWitness (Z 0).core}
  {idx : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Z} {reg : Stage.Regular Z idx}
  (H : PreparedChain later source free Z V)
  (step : PreparedRegularStep (@later m n k b) (Stage.system Z idx ready reg) Z V)

/-- When the preceding history hits the starting anchors and the old
equations vanish along them, the current step is exact after a tail of
its own selected clock. Source: `04-calculus.tex:675–687,943–953`;
`05-elimination.tex:256–262,319–332,1098–1125`. -/
theorem through_implicit_tail (through : H.Through)
    (zero : ∀ᶠ a in atTop, ∀ i, (Z (idx i)).value (V.point a) = 0) :
    ∃ (sub : ℕ → ℕ) (strict : StrictMono sub),
      ((H.implicit idx ready reg step).subsequence sub strict).Through := by
  obtain ⟨N, tail⟩ := eventually_atTop.mp (step.eventually_hit zero)
  let sub := fun a => a + N
  refine ⟨sub, fun _ _ hab => Nat.add_lt_add_right hab _, ?_⟩
  intro a
  change H.rootMap.map ((step.scalarMap 0).map (step.regime.point (sub a))) =
    A.point (H.index (step.clock (sub a)))
  rw [tail (sub a) (Nat.le_add_left _ _)]
  exact through _

end Regular

#print axioms through_start
#print axioms through_startRetested
#print axioms through_absorb
#print axioms through_subsequence
#print axioms through_implicit_tail
#print axioms exactChart

end PreparedChain

end Hilbert16.CleanRoom
