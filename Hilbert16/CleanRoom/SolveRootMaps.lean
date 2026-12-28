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
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.SolveGraphs
import Hilbert16.CleanRoom.SolveRootSlices
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # Growth of the two roots of a replayed solve and of their graph maps

On the frozen balls about the erased anchors, both roots grow with no loss:
their values stay in the unknown balls of their solves, and their jets are
bounded by the implicit bounds. The center graph map moves the frozen
balls about the erased anchors into the frozen balls about the anchors, by
a fixed multiple of their radius. The lifted graph map does too, because
it is within the accuracy of the center graph map, and the accuracy
exceeds the power of the balls.
Source: `04-calculus.tex:675–687,943–953`, `05-elimination.tex:319–332,528–556`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots

theorem scale_half {L : ℝ} (hL : 0 < L) (c t : ℝ) : L * (c / (2 * L) * t) = c * t / 2 := by
  calc L * (c / (2 * L) * t) = c * t * L / (2 * L) := by ring
    _ = c * t / 2 := mul_div_mul_right _ _ hL.ne'

/-- A point of the closed half ball about a root is bounded by the root and
the radius. -/
theorem norm_le_of_mem_half_ball {q : ℕ} {x r : Space q} {R : ℝ} (hR : 0 < R)
    (hx : x ∈ closedBall r (R / 2)) : ‖x‖ ≤ ‖r‖ + R := by
  rw [mem_closedBall, dist_eq_norm] at hx
  calc ‖x‖ = ‖(x - r) + r‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - r‖ + ‖r‖ := norm_add_le _ _
    _ ≤ ‖r‖ + R := by linarith

variable {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {idx : Fin q → Fin (dU + 1)} {readyU : Stage.SolverReady YU} {regU : Stage.Regular YU idx}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {uW : Space q} {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW uW)}
  {idxW : Fin q → Fin (dW + 1)} {readyW : Stage.SolverReady YW} {regW : Stage.Regular YW idxW}

/-- Both roots of a replayed solve grow with no loss on the frozen balls
about the erased anchors. -/
theorem solve_roots_grow (JW : Stage.Solution YW idxW readyW regW)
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
      (fun _ z => solveFields YU idx readyU regU (select (passiveSigma σ q) τF z) l)) :
    (∀ l, GrowIn α ρ power (frozenSlice freeW α) k 0 (fun _ y => JW.2.1.value y l)) ∧
      ∀ l, GrowIn α ρ power (frozenSlice freeW α) k 0
        (fun _ y => JU.2.1.value (select σ τF y) l) := by
  obtain ⟨c', L₁, D, β, P, hc', -, -, hβ0, -, ev⟩ := solve_roots_package JW JU σ τF freeW hk hA
    lim unit hvW hvU zero roomW roomU near grow
  have hRW := JW.1.problem.radius_positive
  have hRU := JU.1.problem.radius_positive
  have hCW : 0 ≤ ‖JW.1.problem.root‖ + JW.1.problem.radius :=
    add_nonneg (norm_nonneg _) hRW.le
  have hCU : 0 ≤ ‖JU.1.problem.root‖ + JU.1.problem.radius :=
    add_nonneg (norm_nonneg _) hRU.le
  refine ⟨fun l => ⟨c', β + (‖JW.1.problem.root‖ + JW.1.problem.radius) + 1, hc',
    by linarith, ?_⟩, fun l => ⟨c', β + (‖JU.1.problem.root‖ + JU.1.problem.radius) + 1, hc',
    by linarith, ?_⟩⟩
  · filter_upwards [ev] with i hi y hy
    obtain ⟨hyW, -, -, -, hb, -⟩ := hi y hy
    have cW : ContDiffAt ℝ ⊤ JW.2.1.value y :=
      JW.2.1.smooth.contDiffAt (JW.1.problem.source_open.mem_nhds hyW)
    refine ⟨contDiffAt_pi.1 (cW.of_le le_top) l, fun j hj => ?_⟩
    rw [pow_zero, mul_one]
    refine (norm_iteratedFDeriv_apply_le (j := j) (cW.of_le le_top) l).trans ?_
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      rw [norm_iteratedFDeriv_zero]
      have := norm_le_of_mem_half_ball hRW (JW.2.1.inside y hyW)
      linarith
    · have := (hb j hpos hj).1
      linarith
  · filter_upwards [ev] with i hi y hy
    obtain ⟨-, hyU, -, -, hb, -⟩ := hi y hy
    have cU : ContDiffAt ℝ ⊤ (JU.2.1.value ∘ select σ τF) y :=
      (JU.2.1.smooth.contDiffAt (JU.1.problem.source_open.mem_nhds hyU)).comp y
        (select σ τF).contDiff.contDiffAt
    refine ⟨contDiffAt_pi.1 (cU.of_le le_top) l, fun j hj => ?_⟩
    rw [pow_zero, mul_one]
    refine (norm_iteratedFDeriv_apply_le (j := j) (cU.of_le le_top) l).trans ?_
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      rw [norm_iteratedFDeriv_zero, Function.comp_apply]
      have := norm_le_of_mem_half_ball hRU (JU.2.1.inside _ hyU)
      linarith
    · have := (hb j hpos hj).2
      linarith

/-- The two graph maps of a replayed solve move the frozen balls about the
erased anchors into the frozen balls about the anchors. -/
theorem solve_graph_maps (JW : Stage.Solution YW idxW readyW regW)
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
      (fun _ z => solveFields YU idx readyU regU (select (passiveSigma σ q) τF z) l)) :
    MapsRegions α ρ power (frozenSlice freeW α) (fun i => realOrdinaryGraphInput (α i) (v i))
        power (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i))
        (fun _ y => realOrdinaryGraphInput y (JU.2.1.value (select σ τF y))) ∧
      MapsRegions α ρ power (frozenSlice freeW α) (fun i => realOrdinaryGraphInput (α i) (v i))
        power (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i))
        (fun _ y => realOrdinaryGraphInput y (JW.2.1.value y)) := by
  obtain ⟨c', L₁, D, β, P, hc', hL₁, hD, -, -, ev⟩ := solve_roots_package JW JU σ τF freeW hk hA
    lim unit hvW hvU zero roomW roomU near grow
  obtain ⟨b, hb⟩ : ∃ x, ‖graphUnknown NW KW q‖ = x := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [← hb]; exact norm_nonneg _
  have hL1 : 0 < L₁ + 1 := by linarith
  -- the center graph point moves by a multiple of the source distance
  have center : ∀ c'' : ℝ, 0 < c'' → ∀ᶠ i in atTop, ∀ y ∈ region α ρ power (frozenSlice freeW α)
      (min c' (c'' / (2 * (L₁ + 1)))) i,
      ‖realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)) -
        realOrdinaryGraphInput (α i) (v i)‖ < c'' * ρ i ^ power / 2 ∧
      ‖JU.2.1.value (select σ τF y) - JW.2.1.value y‖ ≤ D * ρ i ^ A := by
    intro c'' hc''
    filter_upwards [ev, unit] with i hi hu y hy
    have hρp : 0 < ρ i ^ power := pow_pos hu.1 power
    obtain ⟨-, -, d₂, δ, -⟩ := hi y (mem_region_of_le hρp.le (min_le_left _ _) hy)
    refine ⟨?_, δ⟩
    have dy : ‖y - α i‖ < min c' (c'' / (2 * (L₁ + 1))) * ρ i ^ power := by
      have := hy.1
      rwa [mem_ball, dist_eq_norm] at this
    calc _ ≤ L₁ * ‖y - α i‖ := d₂
      _ ≤ (L₁ + 1) * ‖y - α i‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L₁ + 1) * (min c' (c'' / (2 * (L₁ + 1))) * ρ i ^ power) :=
          mul_lt_mul_of_pos_left dy hL1
      _ ≤ (L₁ + 1) * (c'' / (2 * (L₁ + 1)) * ρ i ^ power) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _) hρp.le)
            hL1.le
      _ = c'' * ρ i ^ power / 2 := scale_half hL1 _ _
  have pos : ∀ c'' : ℝ, 0 < c'' → 0 < min c' (c'' / (2 * (L₁ + 1))) := fun c'' hc'' =>
    lt_min hc' (div_pos hc'' (mul_pos two_pos hL1))
  constructor
  · intro c'' hc''
    refine ⟨_, pos c'' hc'', ?_⟩
    filter_upwards [center c'' hc'', unit] with i hi hu y hy
    have hρp : 0 < ρ i ^ power := pow_pos hu.1 power
    refine ⟨?_, graphInput_mem_frozenSlice freeW v hy.2 _⟩
    show dist (realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)))
      (realOrdinaryGraphInput (α i) (v i)) < c'' * ρ i ^ power
    rw [dist_eq_norm]
    have := (hi y hy).1
    have := mul_pos hc'' hρp
    linarith
  · intro c'' hc''
    have hE : 0 < b * D + 1 := by
      have := mul_nonneg hb0 hD
      linarith
    have small : ∀ᶠ i in atTop, ρ i < c'' / (2 * (b * D + 1)) :=
      lim (Iio_mem_nhds (div_pos hc'' (mul_pos two_pos hE)))
    refine ⟨_, pos c'' hc'', ?_⟩
    filter_upwards [center c'' hc'', unit, small] with i hi hu hs y hy
    have hρp : 0 < ρ i ^ power := pow_pos hu.1 power
    obtain ⟨g₂, δ⟩ := hi y hy
    refine ⟨?_, graphInput_mem_frozenSlice freeW v hy.2 _⟩
    show dist (realOrdinaryGraphInput y (JW.2.1.value y))
      (realOrdinaryGraphInput (α i) (v i)) < c'' * ρ i ^ power
    rw [dist_eq_norm]
    have e₁ := graphInput_sub_norm_le y y (JW.2.1.value y) (JU.2.1.value (select σ τF y))
    rw [sub_self, norm_zero, mul_zero, zero_add, norm_sub_rev (JW.2.1.value y), hb] at e₁
    have hAp : ρ i ^ A ≤ ρ i * ρ i ^ power := by
      have e : ρ i ^ A = ρ i ^ (A - power) * ρ i ^ power := by
        rw [← pow_add, Nat.sub_add_cancel hA.le]
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ hρp.le
      calc ρ i ^ (A - power) ≤ ρ i ^ 1 := pow_le_pow_of_le_one hu.1.le hu.2 (by omega)
        _ = ρ i := pow_one _
    have g₁ : ‖realOrdinaryGraphInput y (JW.2.1.value y) -
        realOrdinaryGraphInput y (JU.2.1.value (select σ τF y))‖ ≤ c'' * ρ i ^ power / 2 := by
      calc _ ≤ b * ‖JU.2.1.value (select σ τF y) - JW.2.1.value y‖ := e₁
        _ ≤ b * (D * ρ i ^ A) := mul_le_mul_of_nonneg_left δ hb0
        _ = (b * D) * ρ i ^ A := by ring
        _ ≤ (b * D + 1) * (ρ i * ρ i ^ power) :=
            mul_le_mul (by linarith) hAp (pow_nonneg hu.1.le A) hE.le
        _ ≤ (b * D + 1) * (c'' / (2 * (b * D + 1)) * ρ i ^ power) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs.le hρp.le) hE.le
        _ = c'' * ρ i ^ power / 2 := scale_half hE _ _
    calc ‖realOrdinaryGraphInput y (JW.2.1.value y) - realOrdinaryGraphInput (α i) (v i)‖
        = ‖(realOrdinaryGraphInput y (JW.2.1.value y) -
            realOrdinaryGraphInput y (JU.2.1.value (select σ τF y))) +
          (realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)) -
            realOrdinaryGraphInput (α i) (v i))‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ < c'' * ρ i ^ power / 2 + c'' * ρ i ^ power / 2 := add_lt_add_of_le_of_lt g₁ g₂
      _ = c'' * ρ i ^ power := by ring

#print axioms scale_half
#print axioms norm_le_of_mem_half_ball
#print axioms solve_roots_grow
#print axioms solve_graph_maps

end Hilbert16.CleanRoom
