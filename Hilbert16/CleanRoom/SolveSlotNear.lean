import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BranchGraph
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RegionFamilyD
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.SolveGraphs
import Hilbert16.CleanRoom.SolveRootMaps
import Hilbert16.CleanRoom.SolveRootSlices
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # Slots of a replayed solve through the two graph maps

A slot of the solved stage is a slot of the stage before, read along the
graph of the root. If a lifted slot and the selected center slot are
compared on the frozen balls about the anchors, and the center slot grows
there with no loss, then the lifted slot along the lifted graph and the
center slot along the center graph are compared on the frozen balls about
the erased anchors, to the same order and accuracy. The difference splits
in two: the two slots along the lifted graph, which is the comparison read
through a map with bounded jets; and the center slot along the two graphs,
which are close because the roots are.
Source: `04-calculus.tex:943–953`, `05-elimination.tex:319–332,528–556`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots

/-- The positive jets of a continuous linear map are bounded by its norm. -/
theorem norm_iteratedFDeriv_clm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (x : E) {j : ℕ} (hj : 1 ≤ j) :
    ‖iteratedFDeriv ℝ j L x‖ ≤ ‖L‖ := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have e : fderiv ℝ (L : E → F) = fun _ => L := funext fun y => L.fderiv
  rw [e]
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    exact norm_iteratedFDeriv_zero.le
  · rw [iteratedFDeriv_const_of_ne hpos.ne', Pi.zero_apply, norm_zero]
    exact norm_nonneg _

section Graph

variable {n k q : ℕ}

theorem graph_map_contDiffAt {β : Space (n + k) → Space q} {y : Space (n + k)}
    {N : WithTop ℕ∞} (hβ : ContDiffAt ℝ N β y) :
    ContDiffAt ℝ N (fun y => realOrdinaryGraphInput y (β y)) y := by
  have e : (fun y => realOrdinaryGraphInput y (β y)) =
      fun y => graphSource n k q y + graphUnknown n k q (β y) :=
    funext fun y => (graphSource_add y (β y)).symm
  rw [e]
  exact (graphSource n k q).contDiff.contDiffAt.add
    ((graphUnknown n k q).contDiff.contDiffAt.comp y hβ)

/-- The positive jets of a coordinate of a graph map. -/
theorem graph_map_jets {β : Space (n + k) → Space q} {y : Space (n + k)} {j : ℕ}
    (hβ : ContDiffAt ℝ j β y) (hj : 1 ≤ j) (l : Fin ((n + q) + k)) :
    ‖iteratedFDeriv ℝ j (fun y => realOrdinaryGraphInput y (β y) l) y‖ ≤
      ‖graphSource n k q‖ + ‖graphUnknown n k q‖ * ‖iteratedFDeriv ℝ j β y‖ := by
  have e : (fun y => realOrdinaryGraphInput y (β y)) =
      fun y => graphSource n k q y + graphUnknown n k q (β y) :=
    funext fun y => (graphSource_add y (β y)).symm
  have c1 : ContDiffAt ℝ j (graphSource n k q) y := (graphSource n k q).contDiff.contDiffAt
  have c2 : ContDiffAt ℝ j (fun y => graphUnknown n k q (β y)) y :=
    (graphUnknown n k q).contDiff.contDiffAt.comp y hβ
  refine (norm_iteratedFDeriv_apply_le (graph_map_contDiffAt hβ) l).trans ?_
  rw [e]
  have e2 : iteratedFDeriv ℝ j (fun y => graphSource n k q y + graphUnknown n k q (β y)) y =
      iteratedFDeriv ℝ j (graphSource n k q) y +
        iteratedFDeriv ℝ j (fun y => graphUnknown n k q (β y)) y :=
    iteratedFDeriv_add_apply c1 c2
  rw [e2]
  refine (norm_add_le _ _).trans (add_le_add (norm_iteratedFDeriv_clm_le _ _ hj) ?_)
  exact (graphUnknown n k q).norm_iteratedFDeriv_comp_left hβ le_rfl

/-- The jets of the difference of a coordinate of two graph maps. -/
theorem graph_maps_sub_jets {β β' : Space (n + k) → Space q} {y : Space (n + k)} {j : ℕ}
    (hβ : ContDiffAt ℝ j (fun y => β y - β' y) y) (l : Fin ((n + q) + k)) :
    ‖iteratedFDeriv ℝ j
      (fun y => realOrdinaryGraphInput y (β y) l - realOrdinaryGraphInput y (β' y) l) y‖ ≤
      ‖graphUnknown n k q‖ * ‖iteratedFDeriv ℝ j (fun y => β y - β' y) y‖ := by
  have e : (fun y => realOrdinaryGraphInput y (β y) l - realOrdinaryGraphInput y (β' y) l) =
      fun y => graphUnknown n k q (β y - β' y) l := by
    funext y
    rw [← graphSource_add y (β y), ← graphSource_add y (β' y), map_sub]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [e]
  have hc : ContDiffAt ℝ j (fun y => graphUnknown n k q (β y - β' y)) y :=
    (graphUnknown n k q).contDiff.contDiffAt.comp y hβ
  exact (norm_iteratedFDeriv_apply_le hc l).trans
    ((graphUnknown n k q).norm_iteratedFDeriv_comp_left hβ le_rfl)

end Graph

variable {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {idx : Fin q → Fin (dU + 1)} {readyU : Stage.SolverReady YU} {regU : Stage.Regular YU idx}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {uW : Space q} {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW uW)}
  {idxW : Fin q → Fin (dW + 1)} {readyW : Stage.SolverReady YW} {regW : Stage.Regular YW idxW}

/-- A lifted slot along the lifted graph and the selected center slot along
the center graph are compared on the frozen balls about the erased
anchors. -/
theorem solve_slot_near (JW : Stage.Solution YW idxW readyW regW)
    (JU : Stage.Solution YU idx readyU regU) (σ : Fin NU → Fin NW) (τF : Fin KU → Fin KW)
    {k₁ : ℕ} (freeW : Fin k₁ → Fin KW) {α : ℕ → Space (NW + KW)} {v : ℕ → Space q}
    {ρ : ℕ → ℝ} {power order A : ℕ} (hA : power < A)
    (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (hvW : Tendsto v atTop (𝓝 JW.1.problem.root))
    (hvU : Tendsto v atTop (𝓝 JU.1.problem.root))
    (zero : ∀ᶠ i in atTop, solveFields YU idx readyU regU
      (select (passiveSigma σ q) τF (realOrdinaryGraphInput (α i) (v i))) = 0)
    (roomW : RoomIn α ρ power (frozenSlice freeW α) JW.1.problem.sourceDomain)
    (roomU : RoomIn α ρ power (frozenSlice freeW α)
      (select σ τF ⁻¹' JU.1.problem.sourceDomain))
    (near : ∀ l, NearIn (fun i => realOrdinaryGraphInput (α i) (v i)) ρ power
      (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i)) (order + 1) A
      (fun _ z => solveFields YW idxW readyW regW z l)
      (fun _ z => solveFields YU idx readyU regU (select (passiveSigma σ q) τF z) l))
    (grow : ∀ l, GrowIn (fun i => realOrdinaryGraphInput (α i) (v i)) ρ power
      (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i)) (order + 1 + 1) 0
      (fun _ z => solveFields YU idx readyU regU (select (passiveSigma σ q) τF z) l))
    {fW fU : Space ((NW + q) + KW) → ℝ}
    (hJ : NearIn (fun i => realOrdinaryGraphInput (α i) (v i)) ρ power
      (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i)) order A
      (fun _ => fW) (fun _ => fU))
    (gJ : GrowIn (fun i => realOrdinaryGraphInput (α i) (v i)) ρ power
      (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i)) (order + 2) 0
      (fun _ => fU)) :
    NearIn α ρ power (frozenSlice freeW α) order A
      (fun _ y => fW (realOrdinaryGraphInput y (JW.2.1.value y)))
      (fun _ y => fU (realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)))) := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  have hk : 1 ≤ order + 1 := Nat.le_add_left 1 order
  obtain ⟨c', L₁, D, β, P, hc', -, -, hβ0, hP0, ev⟩ := solve_roots_package JW JU σ τF freeW hk
    hA lim unit hvW hvU zero roomW roomU near grow
  obtain ⟨mapsU, mapsW⟩ := solve_graph_maps JW JU σ τF freeW hk hA lim unit hvW hvU zero
    roomW roomU near grow
  have hS0 := norm_nonneg (graphSource NW KW q)
  have hU0 := norm_nonneg (graphUnknown NW KW q)
  have hGβ : 0 < ‖graphSource NW KW q‖ + ‖graphUnknown NW KW q‖ * β + 1 := by
    have := mul_nonneg hU0 hβ0
    linarith
  -- the jets of the two graph maps
  have growW : ∀ l, GrowDIn α ρ power (frozenSlice freeW α) order 0
      (fun _ y => realOrdinaryGraphInput y (JW.2.1.value y) l) := by
    intro l
    refine ⟨c', ‖graphSource NW KW q‖ + ‖graphUnknown NW KW q‖ * β + 1, hc', hGβ, ?_⟩
    filter_upwards [ev] with i hi y hy
    obtain ⟨hyW, -, -, -, hb, -⟩ := hi y hy
    have cW : ContDiffAt ℝ ⊤ JW.2.1.value y :=
      JW.2.1.smooth.contDiffAt (JW.1.problem.source_open.mem_nhds hyW)
    refine ⟨contDiffAt_pi.1 (graph_map_contDiffAt (cW.of_le le_top)) l, fun j hj1 hj => ?_⟩
    rw [pow_zero, mul_one]
    refine (graph_map_jets (j := j) (cW.of_le le_top) hj1 l).trans ?_
    have := mul_le_mul_of_nonneg_left (hb j hj1 (by omega)).1 hU0
    linarith
  have growU : ∀ l, GrowDIn α ρ power (frozenSlice freeW α) order 0
      (fun _ y => realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)) l) := by
    intro l
    refine ⟨c', ‖graphSource NW KW q‖ + ‖graphUnknown NW KW q‖ * β + 1, hc', hGβ, ?_⟩
    filter_upwards [ev] with i hi y hy
    obtain ⟨-, hyU, -, -, hb, -⟩ := hi y hy
    have cU : ContDiffAt ℝ ⊤ (JU.2.1.value ∘ select σ τF) y :=
      (JU.2.1.smooth.contDiffAt (JU.1.problem.source_open.mem_nhds hyU)).comp y
        (select σ τF).contDiff.contDiffAt
    refine ⟨contDiffAt_pi.1 (graph_map_contDiffAt (cU.of_le le_top)) l, fun j hj1 hj => ?_⟩
    rw [pow_zero, mul_one]
    refine (graph_map_jets (j := j) (cU.of_le le_top) hj1 l).trans ?_
    have := mul_le_mul_of_nonneg_left (hb j hj1 (by omega)).2 hU0
    linarith
  -- the two graph maps are close
  have close : ∀ l, NearIn α ρ power (frozenSlice freeW α) (order + 1) A
      (fun _ y => realOrdinaryGraphInput y (JW.2.1.value y) l)
      (fun _ y => realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)) l) := by
    intro l
    have hPU : 0 < ‖graphUnknown NW KW q‖ * P + 1 := by
      have := mul_nonneg hU0 hP0
      linarith
    refine ⟨c', ‖graphUnknown NW KW q‖ * P + 1, hc', hPU, ?_⟩
    filter_upwards [ev, unit] with i hi hu y hy
    obtain ⟨hyW, hyU, -, -, -, hjet⟩ := hi y hy
    have cW : ContDiffAt ℝ ⊤ JW.2.1.value y :=
      JW.2.1.smooth.contDiffAt (JW.1.problem.source_open.mem_nhds hyW)
    have cU : ContDiffAt ℝ ⊤ (JU.2.1.value ∘ select σ τF) y :=
      (JU.2.1.smooth.contDiffAt (JU.1.problem.source_open.mem_nhds hyU)).comp y
        (select σ τF).contDiff.contDiffAt
    refine ⟨contDiffAt_pi.1 (graph_map_contDiffAt (cW.of_le le_top)) l,
      contDiffAt_pi.1 (graph_map_contDiffAt (cU.of_le le_top)) l, fun j hj => ?_⟩
    have hΔ : ContDiffAt ℝ j (fun y => JW.2.1.value y - (JU.2.1.value ∘ select σ τF) y) y :=
      (cW.sub cU).of_le le_top
    refine (graph_maps_sub_jets (β := JW.2.1.value) (β' := JU.2.1.value ∘ select σ τF)
      hΔ l).trans ?_
    calc ‖graphUnknown NW KW q‖ * ‖iteratedFDeriv ℝ j
          (fun y => JW.2.1.value y - (JU.2.1.value ∘ select σ τF) y) y‖
        ≤ ‖graphUnknown NW KW q‖ * (P * ρ i ^ A) :=
          mul_le_mul_of_nonneg_left (hjet j hj) hU0
      _ = (‖graphUnknown NW KW q‖ * P) * ρ i ^ A := by ring
      _ ≤ (‖graphUnknown NW KW q‖ * P + 1) * ρ i ^ A :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hu.1.le A)
  -- the two slots along the lifted graph
  have termA := NearIn.comp_right' hJ growW mapsW (by rw [mul_zero]; exact Nat.zero_le _) unit
  rw [mul_zero, Nat.sub_zero] at termA
  -- the center slot along the two graphs
  have termB := NearIn.comp_familyD (g := fun _ => fU) close growU gJ (frozenSlice_convex freeW _)
    mapsW mapsU (by rw [mul_zero, add_zero]; exact Nat.zero_le _) unit
  rw [mul_zero, add_zero, Nat.sub_zero] at termB
  exact NearIn.trans termA termB nonneg

#print axioms norm_iteratedFDeriv_clm_le
#print axioms graph_map_contDiffAt
#print axioms graph_map_jets
#print axioms graph_maps_sub_jets
#print axioms solve_slot_near

end Hilbert16.CleanRoom
