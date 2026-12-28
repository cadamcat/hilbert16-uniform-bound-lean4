import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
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
import Hilbert16.CleanRoom.GraphInsert
import Hilbert16.CleanRoom.Hadamard
import Hilbert16.CleanRoom.ImplicitCompare
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.SolveCenterNear
import Hilbert16.CleanRoom.SolveFrozen
import Hilbert16.CleanRoom.SolveGraphs
import Hilbert16.CleanRoom.SolvePoint
import Hilbert16.CleanRoom.SolveRootsAt
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.ImplicitRoots.ImplicitBounds
/-! # The two roots of a replayed solve on the frozen balls

On the frozen balls about erased anchors, the lifted root and the center
root read through the selection are close in `C^order` to the accuracy of
the slot comparisons. The hypotheses are: the center equations vanish at the
selected anchors; the lifted and the selected center fields are compared to
that accuracy on the frozen balls about the anchors; the selected center
fields grow there with no loss through one more order; the accuracy exceeds
the power of the balls; and the anchors' solved blocks converge to the
roots of both solves.

The center root stays within a fixed multiple of the source distance of
the anchor's solved block, because the center equations vanish there. So
its graph point lies in the frozen ball about the anchor, and the lifted
root is within the corrected field difference of it. Then the pointwise
comparison of the two roots applies.
Source: `04-calculus.tex:675–687,943–953`, `05-elimination.tex:319–332,528–556`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots

/-- Components have smaller jets. -/
theorem norm_iteratedFDeriv_apply_le {N s : ℕ} {f : Space N → Space s} {x : Space N} {j : ℕ}
    (hf : ContDiffAt ℝ j f x) (l : Fin s) :
    ‖iteratedFDeriv ℝ j (fun y => f y l) x‖ ≤ ‖iteratedFDeriv ℝ j f x‖ := by
  let L : Space s →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℝ) l
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]
    exact norm_le_pi_norm z l
  have h := L.norm_iteratedFDeriv_comp_left hf le_rfl
  calc ‖iteratedFDeriv ℝ j (fun y => f y l) x‖ = ‖iteratedFDeriv ℝ j (L ∘ f) x‖ := rfl
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j f x‖ := h
    _ ≤ 1 * ‖iteratedFDeriv ℝ j f x‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ = _ := one_mul _

/-- A graph input over a point of the frozen slice of erased anchors lies
in the frozen slice of the anchors. -/
theorem graphInput_mem_frozenSlice {nW kW q k₁ : ℕ} (freeW : Fin k₁ → Fin kW)
    {α : ℕ → Space (nW + kW)} (v : ℕ → Space q) {i : ℕ} {y : Space (nW + kW)}
    (hy : y ∈ frozenSlice freeW α i) (x : Space q) :
    realOrdinaryGraphInput y x ∈
      frozenSlice freeW (fun i => realOrdinaryGraphInput (α i) (v i)) i := by
  intro j
  simp only [realOrdinaryGraphInput, packetFreeInput, Fin.append_right]
  exact hy j

/-- The graph input moves by the source and solved displacements. -/
theorem graphInput_sub_norm_le {n k q : ℕ} (y y' : Space (n + k)) (x x' : Space q) :
    ‖realOrdinaryGraphInput y x - realOrdinaryGraphInput y' x'‖ ≤
      ‖graphSource n k q‖ * ‖y - y'‖ + ‖graphUnknown n k q‖ * ‖x - x'‖ := by
  rw [← graphSource_add, ← graphSource_add]
  have e : graphSource n k q y + graphUnknown n k q x -
      (graphSource n k q y' + graphUnknown n k q x') =
      graphSource n k q (y - y') + graphUnknown n k q (x - x') := by
    rw [map_sub, map_sub]
    abel
  rw [e]
  exact (norm_add_le _ _).trans
    (add_le_add ((graphSource n k q).le_opNorm _) ((graphUnknown n k q).le_opNorm _))

variable {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {idx : Fin q → Fin (dU + 1)} {readyU : Stage.SolverReady YU} {regU : Stage.Regular YU idx}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {uW : Space q} {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW uW)}
  {idxW : Fin q → Fin (dW + 1)} {readyW : Stage.SolverReady YW} {regW : Stage.Regular YW idxW}


/-- The two roots of a replayed solve at one lifted source point near an
erased anchor whose solved block is a zero of the center equations: the
center root moves by a multiple of the source distance, so both graph
points lie in a convex set where the fields are compared and the center
fields have bounded jets. -/
theorem solve_roots_near_point (JW : Stage.Solution YW idxW readyW regW)
    (JU : Stage.Solution YU idx readyU regU) (σ : Fin NU → Fin NW) (τF : Fin KU → Fin KW)
    {k : ℕ} (hk : 1 ≤ k) {LW LU a b : ℝ}
    (hLW : ‖JW.1.problem.linearization.symm.toContinuousLinearMap‖ = LW)
    (hLU : ‖JU.1.problem.linearization.symm.toContinuousLinearMap‖ = LU)
    (ha : ‖graphSource NW KW q‖ = a) (hb : ‖graphUnknown NW KW q‖ = b)
    {α₀ y : Space (NW + KW)} {v₀ : Space q}
    (hyW : y ∈ JW.1.problem.sourceDomain) (hyU : select σ τF y ∈ JU.1.problem.sourceDomain)
    (hv₀ : v₀ ∈ closedBall JU.1.problem.root JU.1.problem.radius)
    (zero : solveFields YU idx readyU regU
      (select (passiveSigma σ q) τF (realOrdinaryGraphInput α₀ v₀)) = 0)
    {S : Set (Space ((NW + q) + KW))} (hS : Convex ℝ S)
    {T : Set (Space (NW + KW))} (hT : Convex ℝ T) (hαT : α₀ ∈ T) (hyT : y ∈ T)
    (TS : ∀ y' ∈ T, realOrdinaryGraphInput y' v₀ ∈ S)
    {R : ℝ} (memS : ∀ x, ‖realOrdinaryGraphInput y x - realOrdinaryGraphInput α₀ v₀‖ < R →
      realOrdinaryGraphInput y x ∈ S)
    {G K ε : ℝ} (hG : 0 ≤ G) (hε : 0 ≤ ε) (hεK : ε ≤ K)
    (smoothU : ∀ z ∈ S, ContDiffAt ℝ (k + 1 : ℕ)
      (solveFields YU idx readyU regU ∘ select (passiveSigma σ q) τF) z)
    (boundU : ∀ z ∈ S, ∀ j ≤ k + 1, ‖iteratedFDeriv ℝ j
      (solveFields YU idx readyU regU ∘ select (passiveSigma σ q) τF) z‖ ≤ G)
    (smoothW : ∀ z ∈ S, ContDiffAt ℝ k (solveFields YW idxW readyW regW) z)
    (leafS : ∀ z ∈ S, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun z => solveFields YW idxW readyW regW z -
      (solveFields YU idx readyU regU ∘ select (passiveSigma σ q) τF) z) z‖ ≤ ε)
    (near₂ : (a + b * (2 * LU * (G * a))) * ‖y - α₀‖ < R / 2)
    (ball₂ : 2 * LU * (G * a) * ‖y - α₀‖ + ‖v₀ - JW.1.problem.root‖ ≤ JW.1.problem.radius)
    (gap₁ : b * (2 * LW * ε) ≤ R / 2) :
    ‖realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)) - realOrdinaryGraphInput α₀ v₀‖ ≤
        (a + b * (2 * LU * (G * a))) * ‖y - α₀‖ ∧
      ‖JU.2.1.value (select σ τF y) - JW.2.1.value y‖ ≤ 2 * LW * ε ∧
      (∀ j, 1 ≤ j → j ≤ k →
        ‖iteratedFDeriv ℝ j JW.2.1.value y‖ ≤ boundSeq (G + K) (2 * max LW LU) a b k ∧
        ‖iteratedFDeriv ℝ j (JU.2.1.value ∘ select σ τF) y‖ ≤
          boundSeq (G + K) (2 * max LW LU) a b k) ∧
      ∀ j ≤ k, ‖iteratedFDeriv ℝ j
        (fun y => JW.2.1.value y - (JU.2.1.value ∘ select σ τF) y) y‖ ≤
          (2 * LW + diffSeq G (2 * max LW LU) a b (boundSeq (G + K) (2 * max LW LU) a b k) k *
            (1 + G * (b * (2 * LW)))) * ε := by
  have hLW0 : 0 ≤ LW := by rw [← hLW]; exact norm_nonneg _
  have hLU0 : 0 ≤ LU := by rw [← hLU]; exact norm_nonneg _
  have ha0 : 0 ≤ a := by rw [← ha]; exact norm_nonneg _
  have hb0 : 0 ≤ b := by rw [← hb]; exact norm_nonneg _
  have hK0 : 0 ≤ K := hε.trans hεK
  have hK'0 : 0 ≤ 2 * max LW LU := mul_nonneg zero_le_two (le_max_of_le_left hLW0)
  have hβ0 : 0 ≤ boundSeq (G + K) (2 * max LW LU) a b k := boundSeq_nonneg _ _ _ _ _
  have hD0 : 0 ≤ diffSeq G (2 * max LW LU) a b (boundSeq (G + K) (2 * max LW LU) a b k) k :=
    diffSeq_nonneg _ _ _ _ _ _
  have hcoef : 0 ≤ 1 + G * (b * (2 * LW)) :=
    add_nonneg zero_le_one (mul_nonneg hG (mul_nonneg hb0 (mul_nonneg zero_le_two hLW0)))
  -- the center root moves by a multiple of the source distance
  have hasD : ∀ y' ∈ T, HasFDerivAt (fun y => solveFields YU idx readyU regU
        (select (passiveSigma σ q) τF (realOrdinaryGraphInput y v₀)))
        ((fderiv ℝ (solveFields YU idx readyU regU ∘ select (passiveSigma σ q) τF)
          (realOrdinaryGraphInput y' v₀)).comp (graphSource NW KW q)) y' := by
    intro y' hy'
    have inner : HasFDerivAt (fun y => realOrdinaryGraphInput y v₀) (graphSource NW KW q) y' := by
      have e : (fun y => realOrdinaryGraphInput y v₀) =
          fun y => graphSource NW KW q y + graphUnknown NW KW q v₀ :=
        funext fun y => (graphSource_add y v₀).symm
      rw [e]
      exact (graphSource NW KW q).hasFDerivAt.add_const _
    have outer := ((smoothU _ (TS y' hy')).differentiableAt
      (by exact_mod_cast Nat.succ_ne_zero k)).hasFDerivAt
    exact outer.comp y' inner
  have centerNear := center_root_near_zero JU σ τF hyU hv₀ zero hT hαT hyT
    (M := G * a) (fun y' hy' => (hasD y' hy').differentiableAt)
    (fun y' hy' => by
      rw [(hasD y' hy').fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine mul_le_mul ?_ ha.le (norm_nonneg _) hG
      rw [← norm_iteratedFDeriv_one]
      exact boundU _ (TS y' hy') 1 (by omega))
  rw [hLU] at centerNear
  have dU : ‖JU.2.1.value (select σ τF y) - v₀‖ ≤ 2 * LU * (G * a) * ‖y - α₀‖ := by
    rw [norm_sub_rev]
    exact centerNear.trans (le_of_eq (by ring))
  -- the center graph point
  have e₂ := graphInput_sub_norm_le y α₀ (JU.2.1.value (select σ τF y)) v₀
  rw [ha, hb] at e₂
  have d₂ : ‖realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)) -
      realOrdinaryGraphInput α₀ v₀‖ ≤ (a + b * (2 * LU * (G * a))) * ‖y - α₀‖ := by
    refine e₂.trans ?_
    calc a * ‖y - α₀‖ + b * ‖JU.2.1.value (select σ τF y) - v₀‖
        ≤ a * ‖y - α₀‖ + b * (2 * LU * (G * a) * ‖y - α₀‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left dU hb0)
      _ = (a + b * (2 * LU * (G * a))) * ‖y - α₀‖ := by ring
  have p₂near : ‖realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)) -
      realOrdinaryGraphInput α₀ v₀‖ < R / 2 := lt_of_le_of_lt d₂ near₂
  have hR : 0 < R := by
    have := norm_nonneg (realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)) -
      realOrdinaryGraphInput α₀ v₀)
    linarith
  have p₂S := memS _ (p₂near.trans (half_lt_self hR))
  -- the center root lies in the lifted unknown ball
  have hxW : JU.2.1.value (select σ τF y) ∈
      closedBall JW.1.problem.root JW.1.problem.radius := by
    rw [mem_closedBall, dist_eq_norm]
    calc ‖JU.2.1.value (select σ τF y) - JW.1.problem.root‖
        = ‖(JU.2.1.value (select σ τF y) - v₀) + (v₀ - JW.1.problem.root)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖JU.2.1.value (select σ τF y) - v₀‖ + ‖v₀ - JW.1.problem.root‖ := norm_add_le _ _
      _ ≤ 2 * LU * (G * a) * ‖y - α₀‖ + ‖v₀ - JW.1.problem.root‖ := add_le_add dU le_rfl
      _ ≤ JW.1.problem.radius := ball₂
  -- the two roots are within the corrected field difference
  have zeroU : solveFields YU idx readyU regU (select (passiveSigma σ q) τF
      (realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)))) = 0 := by
    rw [select_graphInput]
    have e := JU.2.1.equation _ hyU
    rw [solution_equation_append] at e
    exact e
  have leaf₂ : ‖solveFields YW idxW readyW regW (realOrdinaryGraphInput y (JU.2.1.value
      (select σ τF y))) - solveFields YU idx readyU regU (select (passiveSigma σ q) τF
        (realOrdinaryGraphInput y (JU.2.1.value (select σ τF y))))‖ ≤ ε := by
    have h := leafS _ p₂S 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at h
    exact h
  have δ0 : ‖JU.2.1.value (select σ τF y) - JW.2.1.value y‖ ≤ 2 * LW * ε := by
    have e := branch_dist_le_of_zero JW.2.1 hyW hxW
      (G := fun z => solveFields YU idx readyU regU (select (passiveSigma σ q) τF
        (graphInsert NW KW q z)))
      (by simp only [graphInsert_append]; exact zeroU)
    rw [solution_equation_append, graphInsert_append, hLW] at e
    exact e.trans (mul_le_mul_of_nonneg_left leaf₂ (mul_nonneg zero_le_two hLW0))
  -- the lifted graph point
  have e₁ := graphInput_sub_norm_le y y (JW.2.1.value y) (JU.2.1.value (select σ τF y))
  rw [sub_self, norm_zero, mul_zero, zero_add, norm_sub_rev (JW.2.1.value y), hb] at e₁
  have p₁S : realOrdinaryGraphInput y (JW.2.1.value y) ∈ S := by
    refine memS _ ?_
    calc ‖realOrdinaryGraphInput y (JW.2.1.value y) - realOrdinaryGraphInput α₀ v₀‖
        = ‖(realOrdinaryGraphInput y (JW.2.1.value y) -
            realOrdinaryGraphInput y (JU.2.1.value (select σ τF y))) +
          (realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)) -
            realOrdinaryGraphInput α₀ v₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖realOrdinaryGraphInput y (JW.2.1.value y) -
            realOrdinaryGraphInput y (JU.2.1.value (select σ τF y))‖ +
          ‖realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)) -
            realOrdinaryGraphInput α₀ v₀‖ := norm_add_le _ _
      _ < R / 2 + R / 2 := add_lt_add_of_le_of_lt
          (e₁.trans ((mul_le_mul_of_nonneg_left δ0 hb0).trans gap₁)) p₂near
      _ = R := by ring
  -- the jet bounds of the two roots
  have hp₁ : (solutionGraph JW k hk).point y = realOrdinaryGraphInput y (JW.2.1.value y) :=
    graphSource_add _ _
  have hp₂ : (selectGraph JU k hk σ τF).point y =
      realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)) := graphSource_add _ _
  have hJ₁ : ‖((solutionGraph JW k hk).jacobian y).symm.toContinuousLinearMap‖ ≤
      2 * max LW LU :=
    (JW.2.1.inverse_bound y hyW).trans (by
      rw [hLW]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)
  have hJ₂ : ‖((selectGraph JU k hk σ τF).jacobian y).symm.toContinuousLinearMap‖ ≤
      2 * max LW LU :=
    (JU.2.1.inverse_bound _ hyU).trans (by
      rw [hLU]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
  have hβW' : ∀ j, 1 ≤ j → j ≤ k →
      ‖iteratedFDeriv ℝ j JW.2.1.value y‖ ≤ boundSeq (G + K) (2 * max LW LU) a b k := by
    intro j hj1 hjk
    have hb' := implicitGraph_bounded_at (solutionGraph JW k hk) hyW (M := G + K)
      (K := 2 * max LW LU) (a := a) (b := b) (add_nonneg hG hK0) hK'0 ha.le hb.le hJ₁
      (order := k) le_rfl
      (fun j hj1 hjk => by
        rw [hp₁]
        show ‖iteratedFDeriv ℝ j (solveFields YW idxW readyW regW)
          (realOrdinaryGraphInput y (JW.2.1.value y))‖ ≤ G + K
        have hc₁ : ContDiffAt ℝ j (solveFields YW idxW readyW regW)
            (realOrdinaryGraphInput y (JW.2.1.value y)) :=
          (smoothW _ p₁S).of_le (by exact_mod_cast hjk)
        have hc₂ : ContDiffAt ℝ j
            (solveFields YU idx readyU regU ∘ select (passiveSigma σ q) τF)
            (realOrdinaryGraphInput y (JW.2.1.value y)) :=
          (smoothU _ p₁S).of_le (by exact_mod_cast hjk.trans (Nat.le_succ k))
        have e0 : iteratedFDeriv ℝ j (fun z => solveFields YW idxW readyW regW z -
            (solveFields YU idx readyU regU ∘ select (passiveSigma σ q) τF) z)
              (realOrdinaryGraphInput y (JW.2.1.value y)) =
            iteratedFDeriv ℝ j (solveFields YW idxW readyW regW)
              (realOrdinaryGraphInput y (JW.2.1.value y)) -
            iteratedFDeriv ℝ j (solveFields YU idx readyU regU ∘ select (passiveSigma σ q) τF)
              (realOrdinaryGraphInput y (JW.2.1.value y)) :=
          iteratedFDeriv_sub_apply hc₁ hc₂
        have e : iteratedFDeriv ℝ j (solveFields YW idxW readyW regW)
            (realOrdinaryGraphInput y (JW.2.1.value y)) =
            iteratedFDeriv ℝ j (fun z => solveFields YW idxW readyW regW z -
              (solveFields YU idx readyU regU ∘ select (passiveSigma σ q) τF) z)
              (realOrdinaryGraphInput y (JW.2.1.value y)) +
            iteratedFDeriv ℝ j (solveFields YU idx readyU regU ∘ select (passiveSigma σ q) τF)
              (realOrdinaryGraphInput y (JW.2.1.value y)) := by
          rw [e0, sub_add_cancel]
        rw [e]
        refine (norm_add_le _ _).trans ?_
        calc _ ≤ K + G := add_le_add ((leafS _ p₁S j hjk).trans hεK) (boundU _ p₁S j (by omega))
          _ = G + K := add_comm _ _)
      j hj1 hjk
    exact hb'.trans (boundSeq_mono _ _ _ _ hjk)
  have hβU' : ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j (JU.2.1.value ∘ select σ τF) y‖ ≤
      boundSeq (G + K) (2 * max LW LU) a b k := by
    intro j hj1 hjk
    have hb' := implicitGraph_bounded_at (selectGraph JU k hk σ τF) hyU (M := G + K)
      (K := 2 * max LW LU) (a := a) (b := b) (add_nonneg hG hK0) hK'0 ha.le hb.le hJ₂
      (order := k) le_rfl
      (fun j hj1 hjk => by
        rw [hp₂]
        exact (boundU _ p₂S j (by omega)).trans (by linarith))
      j hj1 hjk
    exact hb'.trans (boundSeq_mono _ _ _ _ hjk)
  have hβW : ∀ j, 1 ≤ j → j < k →
      ‖iteratedFDeriv ℝ j JW.2.1.value y‖ ≤ boundSeq (G + K) (2 * max LW LU) a b k :=
    fun j h1 h2 => hβW' j h1 h2.le
  have hβU : ∀ j, 1 ≤ j → j < k → ‖iteratedFDeriv ℝ j (JU.2.1.value ∘ select σ τF) y‖ ≤
      boundSeq (G + K) (2 * max LW LU) a b k := fun j h1 h2 => hβU' j h1 h2.le
  -- the pointwise comparison
  obtain ⟨rc₁, rc₂⟩ := solve_roots_close_at JW JU σ τF hk hyW hyU hxW hS p₁S p₂S hG hε hβ0
    (fun z hz => (smoothU z hz).of_le (by exact_mod_cast le_rfl))
    (fun z hz j _ hj => boundU z hz j hj)
    (smoothW _ p₁S) (leafS _ p₁S) leaf₂ hβW hβU
  simp only [hLW, hLU, ha, hb] at rc₁ rc₂
  have cW : ContDiffAt ℝ ⊤ JW.2.1.value y :=
    JW.2.1.smooth.contDiffAt (JW.1.problem.source_open.mem_nhds hyW)
  have cU : ContDiffAt ℝ ⊤ (JU.2.1.value ∘ select σ τF) y :=
    (JU.2.1.smooth.contDiffAt (JU.1.problem.source_open.mem_nhds hyU)).comp y
      (select σ τF).contDiff.contDiffAt
  refine ⟨d₂, δ0, fun j h1 h2 => ⟨hβW' j h1 h2, hβU' j h1 h2⟩, ?_⟩
  intro j hj
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    rw [norm_iteratedFDeriv_zero]
    calc ‖JW.2.1.value y - (JU.2.1.value ∘ select σ τF) y‖
        = ‖JU.2.1.value (select σ τF y) - JW.2.1.value y‖ := norm_sub_rev _ _
      _ ≤ 2 * LW * ε := rc₁
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (mul_nonneg hD0 hcoef)) hε
  · have e0 : iteratedFDeriv ℝ j (fun y => JW.2.1.value y - (JU.2.1.value ∘ select σ τF) y) y =
        iteratedFDeriv ℝ j JW.2.1.value y - iteratedFDeriv ℝ j (JU.2.1.value ∘ select σ τF) y :=
      iteratedFDeriv_sub_apply (cW.of_le le_top) (cU.of_le le_top)
    rw [e0]
    refine (rc₂ j hpos hj).trans ?_
    have hDj := diffSeq_mono G (2 * max LW LU) a b (boundSeq (G + K) (2 * max LW LU) a b k) hj
    calc diffSeq G (2 * max LW LU) a b (boundSeq (G + K) (2 * max LW LU) a b k) j *
          (ε + G * (b * (2 * LW * ε)))
        = diffSeq G (2 * max LW LU) a b (boundSeq (G + K) (2 * max LW LU) a b k) j *
          (1 + G * (b * (2 * LW))) * ε := by ring
      _ ≤ diffSeq G (2 * max LW LU) a b (boundSeq (G + K) (2 * max LW LU) a b k) k *
          (1 + G * (b * (2 * LW))) * ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDj hcoef) hε
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (mul_nonneg zero_le_two hLW0)) hε

/-- The eventual pointwise package of a replayed solve on the frozen balls
about the erased anchors: both roots are defined, the center graph point
moves by a multiple of the source distance, the roots are within the
accuracy, their jets are bounded, and their jets differ by the accuracy. -/
theorem solve_roots_package (JW : Stage.Solution YW idxW readyW regW)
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
    ∃ c' L₁ D β P : ℝ, 0 < c' ∧ 0 ≤ L₁ ∧ 0 ≤ D ∧ 0 ≤ β ∧ 0 ≤ P ∧
      ∀ᶠ i in atTop, ∀ y ∈ region α ρ power (frozenSlice freeW α) c' i,
        y ∈ JW.1.problem.sourceDomain ∧ select σ τF y ∈ JU.1.problem.sourceDomain ∧
        ‖realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)) -
          realOrdinaryGraphInput (α i) (v i)‖ ≤ L₁ * ‖y - α i‖ ∧
        ‖JU.2.1.value (select σ τF y) - JW.2.1.value y‖ ≤ D * ρ i ^ A ∧
        (∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j JW.2.1.value y‖ ≤ β ∧
          ‖iteratedFDeriv ℝ j (JU.2.1.value ∘ select σ τF) y‖ ≤ β) ∧
        ∀ j ≤ k, ‖iteratedFDeriv ℝ j
          (fun y => JW.2.1.value y - (JU.2.1.value ∘ select σ τF) y) y‖ ≤ P * ρ i ^ A := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  obtain ⟨c₁, K, hc₁, hK, evN⟩ := NearIn.uniform near nonneg
  obtain ⟨c₂, G, hc₂, hG, evG⟩ := GrowIn.uniform grow nonneg
  obtain ⟨c₃, hc₃, evW⟩ := roomW
  obtain ⟨c₄, hc₄, evU⟩ := roomU
  obtain ⟨LW, hLW⟩ : ∃ x, ‖JW.1.problem.linearization.symm.toContinuousLinearMap‖ = x :=
    ⟨_, rfl⟩
  obtain ⟨LU, hLU⟩ : ∃ x, ‖JU.1.problem.linearization.symm.toContinuousLinearMap‖ = x :=
    ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ x, ‖graphSource NW KW q‖ = x := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ x, ‖graphUnknown NW KW q‖ = x := ⟨_, rfl⟩
  have hLW0 : 0 ≤ LW := by rw [← hLW]; exact norm_nonneg _
  have hLU0 : 0 ≤ LU := by rw [← hLU]; exact norm_nonneg _
  have ha0 : 0 ≤ a := by rw [← ha]; exact norm_nonneg _
  have hb0 : 0 ≤ b := by rw [← hb]; exact norm_nonneg _
  -- the constants
  obtain ⟨c₀, hc₀⟩ : ∃ x, min c₁ c₂ = x := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by rw [← hc₀]; exact lt_min hc₁ hc₂
  have c₀₁ : c₀ ≤ c₁ := by rw [← hc₀]; exact min_le_left _ _
  have c₀₂ : c₀ ≤ c₂ := by rw [← hc₀]; exact min_le_right _ _
  obtain ⟨CU, hCU⟩ : ∃ x, 2 * LU * (G * a) = x := ⟨_, rfl⟩
  have hCU0 : 0 ≤ CU := by
    rw [← hCU]; exact mul_nonneg (mul_nonneg zero_le_two hLU0) (mul_nonneg hG.le ha0)
  have hCU1 : 0 < CU + 1 := by linarith
  obtain ⟨L₁, hL₁⟩ : ∃ x, a + b * CU + 1 = x := ⟨_, rfl⟩
  have hL₁0 : 0 < L₁ := by
    rw [← hL₁]
    have := mul_nonneg hb0 hCU0
    linarith
  have hrad := JW.1.problem.radius_positive
  obtain ⟨c', hc'⟩ : ∃ x, min (min c₃ c₄)
      (min (c₀ / (2 * L₁)) (JW.1.problem.radius / (2 * (CU + 1)))) = x := ⟨_, rfl⟩
  have hc'0 : 0 < c' := by
    rw [← hc']
    exact lt_min (lt_min hc₃ hc₄)
      (lt_min (div_pos hc₀0 (mul_pos two_pos hL₁0)) (div_pos hrad (mul_pos two_pos hCU1)))
  have c'₃ : c' ≤ c₃ := by rw [← hc']; exact (min_le_left _ _).trans (min_le_left _ _)
  have c'₄ : c' ≤ c₄ := by rw [← hc']; exact (min_le_left _ _).trans (min_le_right _ _)
  have c'L : c' ≤ c₀ / (2 * L₁) := by
    rw [← hc']; exact (min_le_right _ _).trans (min_le_left _ _)
  have c'R : c' ≤ JW.1.problem.radius / (2 * (CU + 1)) := by
    rw [← hc']; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨E, hE⟩ : ∃ x, b * (2 * LW * K) + 1 = x := ⟨_, rfl⟩
  have hE0 : 0 < E := by
    rw [← hE]
    have := mul_nonneg hb0 (mul_nonneg (mul_nonneg zero_le_two hLW0) hK.le)
    linarith
  obtain ⟨P, hP⟩ : ∃ x, 2 * LW + diffSeq G (2 * max LW LU) a b
      (boundSeq (G + K) (2 * max LW LU) a b k) k * (1 + G * (b * (2 * LW))) = x := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [← hP]
    exact add_nonneg (mul_nonneg zero_le_two hLW0) (mul_nonneg (diffSeq_nonneg _ _ _ _ _ _)
      (add_nonneg zero_le_one (mul_nonneg hG.le (mul_nonneg hb0 (mul_nonneg zero_le_two hLW0)))))
  -- eventual facts
  have small : ∀ᶠ i in atTop, ρ i < c₀ / (2 * E) :=
    lim (Iio_mem_nhds (div_pos hc₀0 (mul_pos two_pos hE0)))
  have vW : ∀ᶠ i in atTop, v i ∈ closedBall JW.1.problem.root (JW.1.problem.radius / 2) :=
    hvW (closedBall_mem_nhds _ (half_pos hrad))
  have vU : ∀ᶠ i in atTop, v i ∈ closedBall JU.1.problem.root JU.1.problem.radius :=
    hvU (closedBall_mem_nhds _ JU.1.problem.radius_positive)
  refine ⟨c', a + b * CU, 2 * LW * K, boundSeq (G + K) (2 * max LW LU) a b k, P * K, hc'0,
    add_nonneg ha0 (mul_nonneg hb0 hCU0), mul_nonneg (mul_nonneg zero_le_two hLW0) hK.le,
    boundSeq_nonneg _ _ _ _ _, mul_nonneg hP0 hK.le, ?_⟩
  filter_upwards [evN, evG, evW, evU, unit, zero, small, vW, vU] with
    i eN eG eW eU hu hzero hsmall hvWi hvUi
  intro y hy
  have hρp : 0 < ρ i ^ power := pow_pos hu.1 power
  have hρp1 : ρ i ^ power ≤ 1 := pow_le_one₀ hu.1.le hu.2
  have hρA1 : ρ i ^ A ≤ 1 := pow_le_one₀ hu.1.le hu.2
  have hρA0 : 0 ≤ ρ i ^ A := pow_nonneg hu.1.le A
  have hyW : y ∈ JW.1.problem.sourceDomain := eW (mem_region_of_le hρp.le c'₃ hy)
  have hyU : select σ τF y ∈ JU.1.problem.sourceDomain := eU (mem_region_of_le hρp.le c'₄ hy)
  have dy : ‖y - α i‖ < c' * ρ i ^ power := by
    have := hy.1
    rwa [mem_ball, dist_eq_norm] at this
  -- the frozen ball about the anchor
  obtain ⟨S, hS⟩ : ∃ S, region (fun i => realOrdinaryGraphInput (α i) (v i)) ρ power
      (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i)) c₀ i = S := ⟨_, rfl⟩
  have hSc : Convex ℝ S := by
    rw [← hS]
    exact (convex_ball _ _).inter (frozenSlice_convex _ _ _)
  have memS : ∀ x : Space q, ∀ y' ∈ frozenSlice freeW α i,
      ‖realOrdinaryGraphInput y' x - realOrdinaryGraphInput (α i) (v i)‖ < c₀ * ρ i ^ power →
      realOrdinaryGraphInput y' x ∈ S := by
    intro x y' hy' h
    rw [← hS]
    refine ⟨?_, graphInput_mem_frozenSlice freeW v hy' x⟩
    rw [mem_ball, dist_eq_norm]
    exact h
  have fN : ∀ z ∈ S, ∀ l,
      ContDiffAt ℝ k (fun z => solveFields YW idxW readyW regW z l) z ∧
      ContDiffAt ℝ k
        (fun z => solveFields YU idx readyU regU (select (passiveSigma σ q) τF z) l) z ∧
      ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun z => solveFields YW idxW readyW regW z l -
        solveFields YU idx readyU regU (select (passiveSigma σ q) τF z) l) z‖ ≤
          K * ρ i ^ A := by
    intro z hz
    rw [← hS] at hz
    exact eN z (mem_region_of_le hρp.le c₀₁ hz)
  have fG : ∀ z ∈ S, ∀ l,
      ContDiffAt ℝ (k + 1 : ℕ)
        (fun z => solveFields YU idx readyU regU (select (passiveSigma σ q) τF z) l) z ∧
      ∀ j ≤ k + 1, ‖iteratedFDeriv ℝ j
        (fun z => solveFields YU idx readyU regU (select (passiveSigma σ q) τF z) l) z‖ *
          ρ i ^ 0 ≤ G := by
    intro z hz
    rw [← hS] at hz
    exact eG z (mem_region_of_le hρp.le c₀₂ hz)
  have smoothU : ∀ z ∈ S, ContDiffAt ℝ (k + 1 : ℕ)
      (solveFields YU idx readyU regU ∘ select (passiveSigma σ q) τF) z := fun z hz =>
    contDiffAt_pi.2 fun l => (fG z hz l).1
  have boundU : ∀ z ∈ S, ∀ j ≤ k + 1, ‖iteratedFDeriv ℝ j
      (solveFields YU idx readyU regU ∘ select (passiveSigma σ q) τF) z‖ ≤ G := by
    intro z hz j hj
    refine norm_iteratedFDeriv_pi_le ((smoothU z hz).of_le (by exact_mod_cast hj)) hG.le
      fun l => ?_
    have h := (fG z hz l).2 j hj
    rwa [pow_zero, mul_one] at h
  have smoothW : ∀ z ∈ S, ContDiffAt ℝ k (solveFields YW idxW readyW regW) z := fun z hz =>
    contDiffAt_pi.2 fun l => (fN z hz l).1
  have leafS : ∀ z ∈ S, ∀ j ≤ k, ‖iteratedFDeriv ℝ j
      (fun z => solveFields YW idxW readyW regW z -
        (solveFields YU idx readyU regU ∘ select (passiveSigma σ q) τF) z) z‖ ≤
          K * ρ i ^ A := by
    intro z hz j hj
    have hc : ContDiffAt ℝ j (fun z => solveFields YW idxW readyW regW z -
        (solveFields YU idx readyU regU ∘ select (passiveSigma σ q) τF) z) z :=
      ((smoothW z hz).sub ((smoothU z hz).of_le (by exact_mod_cast Nat.le_succ k))).of_le
        (by exact_mod_cast hj)
    exact norm_iteratedFDeriv_pi_le hc (mul_nonneg hK.le hρA0) fun l => (fN z hz l).2.2 j hj
  -- the source ball about the erased anchor
  have hT : Convex ℝ (region α ρ power (frozenSlice freeW α) c' i) :=
    (convex_ball _ _).inter (frozenSlice_convex _ _ _)
  have half : ∀ t : ℝ, L₁ * (c₀ / (2 * L₁) * t) = c₀ * t / 2 := fun t => by
    calc L₁ * (c₀ / (2 * L₁) * t) = c₀ * t * L₁ / (2 * L₁) := by ring
      _ = c₀ * t / 2 := mul_div_mul_right _ _ hL₁0.ne'
  have TS : ∀ y' ∈ region α ρ power (frozenSlice freeW α) c' i,
      realOrdinaryGraphInput y' (v i) ∈ S := by
    intro y' hy'
    refine memS _ y' hy'.2 ?_
    have d' : ‖y' - α i‖ < c' * ρ i ^ power := by
      have := hy'.1
      rwa [mem_ball, dist_eq_norm] at this
    have e := graphInput_sub_norm_le y' (α i) (v i) (v i)
    rw [sub_self, norm_zero, mul_zero, add_zero, ha] at e
    calc _ ≤ a * ‖y' - α i‖ := e
      _ ≤ L₁ * ‖y' - α i‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [← hL₁]
          have := mul_nonneg hb0 hCU0
          linarith
      _ < L₁ * (c' * ρ i ^ power) := mul_lt_mul_of_pos_left d' hL₁0
      _ ≤ L₁ * (c₀ / (2 * L₁) * ρ i ^ power) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c'L hρp.le) hL₁0.le
      _ = c₀ * ρ i ^ power / 2 := half _
      _ ≤ c₀ * ρ i ^ power := by
          have := mul_pos hc₀0 hρp
          linarith
  -- the three distance conditions
  have near₂ : (a + b * (2 * LU * (G * a))) * ‖y - α i‖ < c₀ * ρ i ^ power / 2 := by
    rw [hCU]
    calc (a + b * CU) * ‖y - α i‖ ≤ L₁ * ‖y - α i‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [← hL₁]
          linarith
      _ < L₁ * (c' * ρ i ^ power) := mul_lt_mul_of_pos_left dy hL₁0
      _ ≤ L₁ * (c₀ / (2 * L₁) * ρ i ^ power) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c'L hρp.le) hL₁0.le
      _ = c₀ * ρ i ^ power / 2 := half _
  have ball₂ : 2 * LU * (G * a) * ‖y - α i‖ + ‖v i - JW.1.problem.root‖ ≤
      JW.1.problem.radius := by
    rw [hCU]
    have h1 : ‖v i - JW.1.problem.root‖ ≤ JW.1.problem.radius / 2 := by
      have := hvWi
      rwa [mem_closedBall, dist_eq_norm] at this
    have h2 : CU * ‖y - α i‖ ≤ JW.1.problem.radius / 2 := by
      calc CU * ‖y - α i‖ ≤ (CU + 1) * (c' * ρ i ^ power) :=
            mul_le_mul (by linarith) dy.le (norm_nonneg _) hCU1.le
        _ ≤ (CU + 1) * (JW.1.problem.radius / (2 * (CU + 1)) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul c'R hρp1 hρp.le
              (div_pos hrad (mul_pos two_pos hCU1)).le) hCU1.le
        _ = JW.1.problem.radius * (CU + 1) / (2 * (CU + 1)) := by ring
        _ = JW.1.problem.radius / 2 := mul_div_mul_right _ _ hCU1.ne'
    linarith
  have hAp : ρ i ^ A ≤ ρ i * ρ i ^ power := by
    have e : ρ i ^ A = ρ i ^ (A - power) * ρ i ^ power := by
      rw [← pow_add, Nat.sub_add_cancel hA.le]
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hρp.le
    calc ρ i ^ (A - power) ≤ ρ i ^ 1 := pow_le_pow_of_le_one hu.1.le hu.2 (by omega)
      _ = ρ i := pow_one _
  have gap₁ : b * (2 * LW * (K * ρ i ^ A)) ≤ c₀ * ρ i ^ power / 2 := by
    calc b * (2 * LW * (K * ρ i ^ A)) = (b * (2 * LW * K)) * ρ i ^ A := by ring
      _ ≤ E * (ρ i * ρ i ^ power) := by
          refine mul_le_mul ?_ hAp hρA0 hE0.le
          rw [← hE]
          linarith
      _ ≤ E * (c₀ / (2 * E) * ρ i ^ power) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall.le hρp.le) hE0.le
      _ = c₀ * ρ i ^ power * E / (2 * E) := by ring
      _ = c₀ * ρ i ^ power / 2 := mul_div_mul_right _ _ hE0.ne'
  -- the pointwise comparison
  have pt := solve_roots_near_point JW JU σ τF hk hLW hLU ha hb hyW hyU hvUi hzero hSc hT
    ⟨mem_ball_self (mul_pos hc'0 hρp), frozenSlice_anchor _ _ _⟩ hy TS
    (R := c₀ * ρ i ^ power) (fun x h => memS x y hy.2 h) hG.le (mul_nonneg hK.le hρA0)
    (mul_le_of_le_one_right hK.le hρA1) smoothU boundU smoothW leafS near₂ ball₂ gap₁
  rw [hP] at pt
  obtain ⟨d₂, δ0, hβ, hjet⟩ := pt
  rw [hCU] at d₂
  exact ⟨hyW, hyU, d₂, δ0.trans (le_of_eq (by ring)), hβ,
    fun j hj => (hjet j hj).trans (le_of_eq (by ring))⟩

/-- The two roots of a replayed solve are close in `C^order` on the frozen
balls about the erased anchors. -/
theorem solve_roots_near_slices (JW : Stage.Solution YW idxW readyW regW)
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
    ∀ l, NearIn α ρ power (frozenSlice freeW α) k A (fun _ y => JW.2.1.value y l)
      (fun _ y => JU.2.1.value (select σ τF y) l) := by
  obtain ⟨c', L₁, D, β, P, hc', -, -, -, hP, ev⟩ := solve_roots_package JW JU σ τF freeW hk hA lim
    unit hvW hvU zero roomW roomU near grow
  intro l
  refine ⟨c', P + 1, hc', by linarith, ?_⟩
  filter_upwards [ev, unit] with i hi hu y hy
  obtain ⟨hyW, hyU, -, -, -, hjet⟩ := hi y hy
  have hρA0 : 0 ≤ ρ i ^ A := pow_nonneg hu.1.le A
  have cW : ContDiffAt ℝ ⊤ JW.2.1.value y :=
    JW.2.1.smooth.contDiffAt (JW.1.problem.source_open.mem_nhds hyW)
  have cU : ContDiffAt ℝ ⊤ (JU.2.1.value ∘ select σ τF) y :=
    (JU.2.1.smooth.contDiffAt (JU.1.problem.source_open.mem_nhds hyU)).comp y
      (select σ τF).contDiff.contDiffAt
  refine ⟨contDiffAt_pi.1 (cW.of_le le_top) l, contDiffAt_pi.1 (cU.of_le le_top) l,
    fun j hj => ?_⟩
  have hΦ : ContDiffAt ℝ j (fun y => JW.2.1.value y - (JU.2.1.value ∘ select σ τF) y) y :=
    (cW.sub cU).of_le le_top
  refine (norm_iteratedFDeriv_apply_le hΦ l).trans ((hjet j hj).trans ?_)
  exact mul_le_mul_of_nonneg_right (by linarith) hρA0

#print axioms norm_iteratedFDeriv_apply_le
#print axioms graphInput_mem_frozenSlice
#print axioms graphInput_sub_norm_le
#print axioms solve_roots_near_point
#print axioms solve_roots_package
#print axioms solve_roots_near_slices

end Hilbert16.CleanRoom
