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
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.BranchGraph
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ImplicitCompare
import Hilbert16.CleanRoom.JetsAlong
import Hilbert16.CleanRoom.JetsNear
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveFieldsNear
import Hilbert16.CleanRoom.SolveGraphs
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackSolvedInput
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.ImplicitRoots.ImplicitBounds
/-! # Derivative bounds at tracked inputs of an implicit chart

The graph inputs track the anchors before the solve. The positive
equations have bounded jets there and the chosen implicit branch has
bounded inverse Jacobian. The implicit differentiation formula therefore
bounds the jets of every solved coordinate at the tracking points.
Source: `04-calculus.tex:197–220,675–687,943–953`, `05-elimination.tex:264–269,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d q : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {u : Space q} {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {idx : Fin q → Fin (d + 1)}
  {reg : Stage.Regular Y idx} (H : StageHistory source Y B)

theorem StageHistory.equation_jets_along (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx)
    {t : ℕ → Space ((n + q) + k)} {s : ℕ → ℕ} (h : Tracks B.point (Fin.append b u) t s)
    (inside : ∀ᶠ i in atTop, t i ∈ (Y 0).core.realDomain) (order : ℕ) :
    JetsAlong t order (solveFields Y idx H.ready reg) := by
  refine JetsAlong.pi fun l => ?_
  obtain ⟨r, D, hr, hD, ev⟩ := H.jets_near (.base (idx l)) rfl (H.positive (idx l)) order 1
  refine ⟨D, hD, ?_⟩
  filter_upwards [h.1.eventually ev, h.near hr, h.2.2 1 one_pos, inside] with i hi hn hf hy
  have room := (H.slot_domain (idx l)).symm.subset hy
  have near := (hn (t i) (by simpa using half_pos hr)).1
  have eq := solveFields_eventuallyEq (indices := idx) (ready := H.ready) (reg := reg) hy l
  refine ⟨solveFields_contDiffAt order hy l, ?_⟩
  · intro j _ hj
    rw [(eq.iteratedFDeriv ℝ j).self_of_nhds]
    exact hi (t i) room near (fun l => (hf l).le) j hj

/-- Derivatives of the graph input, including mixed free derivatives.
The control on the equations is needed only at graph points. -/
theorem StageHistory.solution_jets_along (J : Stage.Solution Y idx H.ready reg)
    {s t : ℕ → ℕ} (hs : Tendsto s atTop atTop) {y : ℕ → Space (n + k)}
    (h : Tracks (fun i => eraseGraphState (B.point (s i))) b y t)
    (inside : ∀ᶠ i in atTop, y i ∈ (J.scalar 0).core.realDomain) (order : ℕ) :
    JetsAlong y order J.input := by
  have pre := H.tracks_solved_input J hs h inside
  obtain ⟨M, hM, ev⟩ := H.equation_jets_along idx reg pre
    (inside.mono fun _ hy => (J.actual 0 hy).1) order
  let G := solutionGraph J (order + 1) (by omega)
  let K := 2 * ‖J.1.problem.linearization.symm.toContinuousLinearMap‖
  let C := boundSeq M K ‖G.A‖ ‖G.B‖ order
  have root : JetsAlong y order J.2.1.value := by
    refine ⟨1 + |C|, by positivity, ?_⟩
    filter_upwards [ev, inside] with i hi hy
    have dom := J.source_of_scalar hy
    have smooth := J.2.1.smooth.contDiffAt (J.1.problem.source_open.mem_nhds dom)
    have bound : ‖(G.jacobian (y i)).symm.toContinuousLinearMap‖ ≤ K :=
      J.2.1.inverse_bound (y i) dom
    have point : G.point (y i) = J.input (y i) := graphSource_add _ _
    have jets := implicitGraph_bounded_at G dom hM.le (show 0 ≤ K by unfold K; positivity)
      (a := ‖G.A‖) (b := ‖G.B‖) le_rfl le_rfl bound (order := order) (Nat.le_succ _)
      (fun j hj1 hj => by rw [point]; exact hi.2 j hj1 hj)
    refine ⟨smooth.of_le le_top, fun j hj1 hj => ?_⟩
    exact (jets j hj1 hj).trans ((boundSeq_mono _ _ _ _ hj).trans
      ((le_abs_self C).trans (le_add_of_nonneg_left zero_le_one)))
  apply JetsAlong.pi
  intro l
  induction l using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left j =>
      simp only [Stage.Solution.input, realOrdinaryGraphInput, packetOrdinaryInput, Fin.append_left]
      exact JetsAlong.clm (ContinuousLinearMap.proj _)
    | right j =>
      simp only [Stage.Solution.input, realOrdinaryGraphInput, Fin.append_left, Fin.append_right]
      exact root.apply j
  | right j =>
    simp only [Stage.Solution.input, realOrdinaryGraphInput, packetFreeInput, Fin.append_right]
    exact JetsAlong.clm (ContinuousLinearMap.proj _)

#print axioms StageHistory.equation_jets_along
#print axioms StageHistory.solution_jets_along

end Hilbert16.CleanRoom
