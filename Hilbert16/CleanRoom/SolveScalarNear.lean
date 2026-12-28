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
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.SolveFieldsNear
import Hilbert16.CleanRoom.SolveFrozen
import Hilbert16.CleanRoom.SolveGraphs
import Hilbert16.CleanRoom.SolveRootMaps
import Hilbert16.CleanRoom.SolveRootSlices
import Hilbert16.CleanRoom.SolveSlotNear
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # The slots of the solved stages of a replay

A slot of a solved stage is, near every point of its room, the slot before
read along the graph of the root. So the comparison of a lifted slot along
the lifted graph with the selected center slot along the center graph is
the comparison of the solved lifted slot with the selected solved center
slot, on the frozen balls about the erased anchors inside both solved
rooms; and the growth of a selected center slot pulls back along the
center graph to the growth of the selected solved center slot.
Source: `04-calculus.tex:943–953`, `05-elimination.tex:319–332,528–556`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology Nat ContDiff
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

section Pull

variable {N M : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space N)}
  {a' : ℕ → Space M} {power' : ℕ} {slice' : ℕ → Set (Space M)}

namespace GrowIn

/-- `comp_right` with the growth of the map for its derivatives of positive
order only: the values of the map need not be bounded. -/
theorem comp_right' {order B₀ B : ℕ} {f : ℕ → Space M → ℝ} {Φ : ℕ → Space N → Space M}
    (h : GrowIn a' ρ power' slice' order B₀ f)
    (grow : ∀ l, GrowDIn a ρ power slice order B (fun i x => Φ i x l))
    (maps : MapsRegions a ρ power slice a' power' slice' Φ)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    GrowIn a ρ power slice order (B₀ + order * B) (fun i x => f i (Φ i x)) := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  obtain ⟨c', K, hc', hK, ev⟩ := h
  obtain ⟨c₁, hc₁, evm⟩ := maps c' hc'
  obtain ⟨c₂, G, hc₂, hG, ev₂⟩ := GrowDIn.uniform grow nonneg
  refine ⟨min c₁ c₂, (order)! * K * (1 + G) ^ order, lt_min hc₁ hc₂, by positivity, ?_⟩
  filter_upwards [ev, evm, ev₂, unit] with i e em e₂ hu x hx
  have hρ := hu.1
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ.le power
  have x₁ := mem_region_of_le scale (min_le_left _ _) hx
  have x₂ := mem_region_of_le scale (min_le_right _ _) hx
  obtain ⟨sf, d⟩ := e _ (em x x₁)
  have sΦ : ContDiffAt ℝ order (Φ i) x := contDiffAt_pi.2 fun l => (e₂ x x₂ l).1
  refine ⟨sf.comp x sΦ, fun j hj => ?_⟩
  have hρ0 : 0 < ρ i ^ B₀ := pow_pos hρ B₀
  have fdb := norm_iteratedFDeriv_comp_le_at (sf.of_le (by exact_mod_cast hj))
    (sΦ.of_le (by exact_mod_cast hj))
    (C := K / ρ i ^ B₀) (D := (1 + G) / ρ i ^ B)
    (fun k hk => by rw [le_div_iff₀ hρ0]; exact d k (hk.trans hj))
    (fun k hk1 hk => growth_powers' hρ hu.2 hG sΦ
      (fun l j' hj1 hj' => (e₂ x x₂ l).2 j' hj1 hj') k hk1 (hk.trans hj))
  have sc := faa_scale hρ hu.2 hG.le (B := B) hj
  have eq : (fun z => f i (Φ i z)) = f i ∘ Φ i := rfl
  rw [eq, pow_add]
  calc ‖iteratedFDeriv ℝ j (f i ∘ Φ i) x‖ * (ρ i ^ B₀ * ρ i ^ (order * B))
      ≤ j ! * (K / ρ i ^ B₀) * ((1 + G) / ρ i ^ B) ^ j * (ρ i ^ B₀ * ρ i ^ (order * B)) :=
        mul_le_mul_of_nonneg_right fdb (by positivity)
    _ = j ! * K * (((1 + G) / ρ i ^ B) ^ j * ρ i ^ (order * B)) * (ρ i ^ B₀ / ρ i ^ B₀) := by
        ring
    _ = j ! * K * (((1 + G) / ρ i ^ B) ^ j * ρ i ^ (order * B)) := by
        rw [div_self hρ0.ne', mul_one]
    _ ≤ j ! * K * (1 + G) ^ order := mul_le_mul_of_nonneg_left sc (by positivity)
    _ ≤ (order)! * K * (1 + G) ^ order :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.factorial_le hj) hK.le) (by positivity)

end GrowIn

end Pull

section Scalar

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {indices : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y indices}

/-- Near a point of the solved room, a solved slot is the slot before read
along the graph of the root. -/
theorem scalar_eventuallyEq (J : Stage.Solution Y indices ready reg) (i : Fin (d + 1))
    {y : Space (n + k)} (hy : y ∈ (J.scalar 0).core.realDomain) :
    (J.scalar i).value =ᶠ[𝓝 y] fun y => (Y i).value (realOrdinaryGraphInput y (J.2.1.value y)) := by
  have hdom : (J.scalar i).core.realDomain = (J.scalar 0).core.realDomain :=
    J.scalar_ready.2.2.2 i
  filter_upwards [(J.scalar 0).core.realDomain_open.mem_nhds hy] with y' hy'
  have hy'' : y' ∈ (J.scalar i).core.realDomain := by rw [hdom]; exact hy'
  exact (J.actual i hy'').2

/-- A solved slot is smooth at a point of the solved room. -/
theorem scalar_contDiffAt (J : Stage.Solution Y indices ready reg) (i : Fin (d + 1))
    {y : Space (n + k)} (hy : y ∈ (J.scalar 0).core.realDomain) (N : WithTop ℕ∞) :
    ContDiffAt ℝ N (J.scalar i).value y := by
  have hdom : (J.scalar i).core.realDomain = (J.scalar 0).core.realDomain :=
    J.scalar_ready.2.2.2 i
  have hy' : y ∈ (J.scalar i).core.realDomain := by rw [hdom]; exact hy
  exact ((J.scalar i).analytic y hy').contDiffAt.of_le le_top

end Scalar

variable {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {idx : Fin q → Fin (dU + 1)} {readyU : Stage.SolverReady YU} {regU : Stage.Regular YU idx}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {uW : Space q} {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW uW)}
  {idxW : Fin q → Fin (dW + 1)} {readyW : Stage.SolverReady YW} {regW : Stage.Regular YW idxW}

/-- A slot read along the center graph agrees, near the points of the
selected solved center room, with the selected solved center slot. -/
theorem select_scalar_eventuallyEq (JU : Stage.Solution YU idx readyU regU) {NW KW : ℕ}
    (σ : Fin NU → Fin NW) (τF : Fin KU → Fin KW) (i : Fin (dU + 1)) {y : Space (NW + KW)}
    (hy : select σ τF y ∈ (JU.scalar 0).core.realDomain) :
    (fun y => ((YU i).value ∘ select (passiveSigma σ q) τF)
        (realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)))) =ᶠ[𝓝 y]
      (JU.scalar i).value ∘ select σ τF := by
  have e := (scalar_eventuallyEq JU i hy).comp_tendsto ((select σ τF).continuous.tendsto y)
  have eq : (fun y => ((YU i).value ∘ select (passiveSigma σ q) τF)
      (realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)))) =
      (fun y => (YU i).value (realOrdinaryGraphInput y (JU.2.1.value y))) ∘ select σ τF := by
    funext y
    simp only [Function.comp_apply, select_graphInput]
  rw [eq]
  exact e.symm

/-- The jets of positive order of both graph maps of a replayed solve are
bounded on the frozen balls about the erased anchors. -/
theorem solve_graph_growD (JW : Stage.Solution YW idxW readyW regW)
    (JU : Stage.Solution YU idx readyU regU) (σ : Fin NU → Fin NW) (τF : Fin KU → Fin KW)
    {k₁ : ℕ} (freeW : Fin k₁ → Fin KW) {α : ℕ → Space (NW + KW)} {v : ℕ → Space q}
    {ρ : ℕ → ℝ} {power k A : ℕ} (hk : 1 ≤ k) (hA : power < A)
    (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (hvW : Tendsto v atTop (𝓝 JW.1.problem.root))
    (hvU : Tendsto v atTop (𝓝 JU.1.problem.root))
    (zero : ∀ᶠ i in atTop, solveFields YU idx readyU regU
      (select (passiveSigma σ q) τF (realOrdinaryGraphInput (α i) (v i))) = 0)
    (roomW : RoomIn α ρ power (frozenSlice freeW α) JW.1.problem.sourceDomain)
    (roomU : RoomIn α ρ power (frozenSlice freeW α)
      (select σ τF ⁻¹' JU.1.problem.sourceDomain))
    (near : ∀ l, NearIn (fun i => realOrdinaryGraphInput (α i) (v i)) ρ power
      (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i)) k A
      (fun _ z => solveFields YW idxW readyW regW z l)
      (fun _ z => solveFields YU idx readyU regU (select (passiveSigma σ q) τF z) l))
    (grow : ∀ l, GrowIn (fun i => realOrdinaryGraphInput (α i) (v i)) ρ power
      (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i)) (k + 1) 0
      (fun _ z => solveFields YU idx readyU regU (select (passiveSigma σ q) τF z) l))
    {order : ℕ} (ho : order ≤ k) :
    (∀ l, GrowDIn α ρ power (frozenSlice freeW α) order 0
      (fun _ y => realOrdinaryGraphInput y (JW.2.1.value y) l)) ∧
    ∀ l, GrowDIn α ρ power (frozenSlice freeW α) order 0
      (fun _ y => realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)) l) := by
  obtain ⟨c', L₁, D, β, P, hc', -, -, hβ0, -, ev⟩ := solve_roots_package JW JU σ τF freeW hk
    hA lim unit hvW hvU zero roomW roomU near grow
  have hU0 := norm_nonneg (graphUnknown NW KW q)
  have hGβ : 0 < ‖graphSource NW KW q‖ + ‖graphUnknown NW KW q‖ * β + 1 := by
    have := mul_nonneg hU0 hβ0
    have := norm_nonneg (graphSource NW KW q)
    linarith
  constructor
  · intro l
    refine ⟨c', ‖graphSource NW KW q‖ + ‖graphUnknown NW KW q‖ * β + 1, hc', hGβ, ?_⟩
    filter_upwards [ev] with i hi y hy
    obtain ⟨hyW, -, -, -, hb, -⟩ := hi y hy
    have cW : ContDiffAt ℝ ⊤ JW.2.1.value y :=
      JW.2.1.smooth.contDiffAt (JW.1.problem.source_open.mem_nhds hyW)
    refine ⟨contDiffAt_pi.1 (graph_map_contDiffAt (cW.of_le le_top)) l, fun j hj1 hj => ?_⟩
    rw [pow_zero, mul_one]
    refine (graph_map_jets (j := j) (cW.of_le le_top) hj1 l).trans ?_
    have := mul_le_mul_of_nonneg_left (hb j hj1 (hj.trans ho)).1 hU0
    linarith
  · intro l
    refine ⟨c', ‖graphSource NW KW q‖ + ‖graphUnknown NW KW q‖ * β + 1, hc', hGβ, ?_⟩
    filter_upwards [ev] with i hi y hy
    obtain ⟨-, hyU, -, -, hb, -⟩ := hi y hy
    have cU : ContDiffAt ℝ ⊤ (JU.2.1.value ∘ select σ τF) y :=
      (JU.2.1.smooth.contDiffAt (JU.1.problem.source_open.mem_nhds hyU)).comp y
        (select σ τF).contDiff.contDiffAt
    refine ⟨contDiffAt_pi.1 (graph_map_contDiffAt (cU.of_le le_top)) l, fun j hj1 hj => ?_⟩
    rw [pow_zero, mul_one]
    refine (graph_map_jets (j := j) (cU.of_le le_top) hj1 l).trans ?_
    have := mul_le_mul_of_nonneg_left (hb j hj1 (hj.trans ho)).2 hU0
    linarith

/-- A solved lifted slot and the selected solved center slot are compared on
the frozen balls about the erased anchors inside both solved rooms. -/
theorem solve_scalar_near (JW : Stage.Solution YW idxW readyW regW)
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
    (τB : Fin (dU + 1) → Fin (dW + 1)) (i : Fin (dU + 1))
    (hJ : NearIn (fun i => realOrdinaryGraphInput (α i) (v i)) ρ power
      (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i)) order A
      (fun _ => (YW (τB i)).value) (fun _ => (YU i).value ∘ select (passiveSigma σ q) τF))
    (gJ : GrowIn (fun i => realOrdinaryGraphInput (α i) (v i)) ρ power
      (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i)) (order + 2) 0
      (fun _ => (YU i).value ∘ select (passiveSigma σ q) τF))
    (roomW' : RoomIn α ρ power (frozenSlice freeW α) (JW.scalar 0).core.realDomain)
    (roomU' : RoomIn α ρ power (frozenSlice freeW α)
      (select σ τF ⁻¹' (JU.scalar 0).core.realDomain)) :
    NearIn α ρ power (frozenSlice freeW α) order A (fun _ => (JW.scalar (τB i)).value)
      (fun _ => (JU.scalar i).value ∘ select σ τF) := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  have base := solve_slot_near JW JU σ τF freeW hA lim unit hvW hvU zero roomW roomU near grow
    hJ gJ
  obtain ⟨cW, hcW, evW⟩ := roomW'
  obtain ⟨cU, hcU, evU⟩ := roomU'
  refine NearIn.of_agree base ⟨cW, hcW, ?_⟩ ⟨cU, hcU, ?_⟩ nonneg
  · filter_upwards [evW] with j hj y hy
    have hy0 : y ∈ (JW.scalar 0).core.realDomain := hj hy
    exact ⟨scalar_contDiffAt JW (τB i) hy0 _, scalar_eventuallyEq JW (τB i) hy0⟩
  · filter_upwards [evU] with j hj y hy
    have hy0 : select σ τF y ∈ (JU.scalar 0).core.realDomain := hj hy
    have e := select_scalar_eventuallyEq JU σ τF i hy0
    have cg : ContDiffAt ℝ order ((JU.scalar i).value ∘ select σ τF) y :=
      (scalar_contDiffAt JU i hy0 _).comp y (select σ τF).contDiff.contDiffAt
    exact ⟨cg.congr_of_eventuallyEq e, e⟩

/-- A selected solved center slot grows with no loss on the frozen balls
about the erased anchors inside the selected solved center room, when the
selected center slot grows with no loss on the frozen balls about the
anchors. -/
theorem solve_scalar_grow (JW : Stage.Solution YW idxW readyW regW)
    (JU : Stage.Solution YU idx readyU regU) (σ : Fin NU → Fin NW) (τF : Fin KU → Fin KW)
    {k₁ : ℕ} (freeW : Fin k₁ → Fin KW) {α : ℕ → Space (NW + KW)} {v : ℕ → Space q}
    {ρ : ℕ → ℝ} {power k A : ℕ} (hk : 1 ≤ k) (hA : power < A)
    (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (hvW : Tendsto v atTop (𝓝 JW.1.problem.root))
    (hvU : Tendsto v atTop (𝓝 JU.1.problem.root))
    (zero : ∀ᶠ i in atTop, solveFields YU idx readyU regU
      (select (passiveSigma σ q) τF (realOrdinaryGraphInput (α i) (v i))) = 0)
    (roomW : RoomIn α ρ power (frozenSlice freeW α) JW.1.problem.sourceDomain)
    (roomU : RoomIn α ρ power (frozenSlice freeW α)
      (select σ τF ⁻¹' JU.1.problem.sourceDomain))
    (near : ∀ l, NearIn (fun i => realOrdinaryGraphInput (α i) (v i)) ρ power
      (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i)) k A
      (fun _ z => solveFields YW idxW readyW regW z l)
      (fun _ z => solveFields YU idx readyU regU (select (passiveSigma σ q) τF z) l))
    (grow : ∀ l, GrowIn (fun i => realOrdinaryGraphInput (α i) (v i)) ρ power
      (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i)) (k + 1) 0
      (fun _ z => solveFields YU idx readyU regU (select (passiveSigma σ q) τF z) l))
    {order : ℕ} (ho : order ≤ k) (i : Fin (dU + 1))
    (gJ : GrowIn (fun i => realOrdinaryGraphInput (α i) (v i)) ρ power
      (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i)) order 0
      (fun _ => (YU i).value ∘ select (passiveSigma σ q) τF))
    (roomU' : RoomIn α ρ power (frozenSlice freeW α)
      (select σ τF ⁻¹' (JU.scalar 0).core.realDomain)) :
    GrowIn α ρ power (frozenSlice freeW α) order 0
      (fun _ => (JU.scalar i).value ∘ select σ τF) := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  obtain ⟨-, growU⟩ := solve_graph_growD JW JU σ τF freeW hk hA lim unit hvW hvU zero roomW
    roomU near grow ho
  obtain ⟨mapsU, -⟩ := solve_graph_maps JW JU σ τF freeW hk hA lim unit hvW hvU zero roomW
    roomU near grow
  have pulled := GrowIn.comp_right' gJ growU mapsU unit
  rw [mul_zero, add_zero] at pulled
  obtain ⟨cU, hcU, evU⟩ := roomU'
  refine GrowIn.of_eventuallyEq pulled ⟨cU, hcU, ?_⟩ nonneg
  filter_upwards [evU] with j hj y hy
  exact select_scalar_eventuallyEq JU σ τF i (hj hy)

#print axioms GrowIn.comp_right'
#print axioms scalar_eventuallyEq
#print axioms scalar_contDiffAt
#print axioms select_scalar_eventuallyEq
#print axioms solve_graph_growD
#print axioms solve_scalar_near
#print axioms solve_scalar_grow

end Hilbert16.CleanRoom
