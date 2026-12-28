import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.GraphInsert
import Hilbert16.CleanRoom.ImplicitCompare
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.SolveFrozen
import Hilbert16.EliminationNumerics.Blocks
import Hilbert16.ImplicitRoots.ImplicitBounds
/-! # Solve branches as implicit graphs

A real branch of a regular implicit problem is close to any point of its
unknown ball by twice the corrected residual there: the corrected map
contracts by one half. When the equation is a field read along linear
parts, the branch is an implicit graph of that field. Reading such a graph
through linear maps that intertwine the linear parts gives another implicit
graph, with the composed field and branch. The solved equations of a chart
are its slot fields along the graph insertion, so a center solve, read
through the selection, and the lifted solve are implicit graphs with the
same linear parts on the lifted source.
Source: `04-calculus.tex:675–687,943–953`, `05-elimination.tex:319–332,528–556`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots
  Hilbert16.EliminationNumerics

/-- A point of the unknown ball is within twice the corrected residual of
the branch. -/
theorem branch_dist_le_residual {p q : ℕ} {P : RealRegularImplicitProblem p q}
    (B : RealOrdinaryBranch P) {y : Space p} (hy : y ∈ P.sourceDomain) {x : Space q}
    (hx : x ∈ closedBall P.root P.radius) :
    ‖x - B.value y‖ ≤ 2 * ‖P.linearization.symm (P.equation (Fin.append y x))‖ := by
  let h : Space q → Space q := fun v => P.equation (Fin.append y v)
  let g : Space q → Space q := fun v => v - P.linearization.symm (h v)
  have hβ : B.value y ∈ closedBall P.root P.radius :=
    closedBall_subset_closedBall (by linarith [P.radius_positive]) (B.inside y hy)
  have hdiff : ∀ v ∈ closedBall P.root P.radius, DifferentiableAt ℝ h v := fun v hv => by
    have inner : HasFDerivAt (fun u : Space q => srcIncl p q y + unkIncl p q u) (unkIncl p q) v :=
      (unkIncl p q).hasFDerivAt.const_add _
    have e : h = P.equation ∘ fun u => srcIncl p q y + unkIncl p q u := by
      funext u
      simp only [h, Function.comp_apply, ← append_eq_add]
    rw [e]
    have hmem : srcIncl p q y + unkIncl p q v ∈ P.ambient := by
      rw [← append_eq_add]
      exact P.full_room y hy v hv
    exact (P.analytic _ hmem).differentiableAt.comp v inner.differentiableAt
  have hg : ∀ v ∈ closedBall P.root P.radius, HasFDerivAt g
      (ContinuousLinearMap.id ℝ (Space q) -
        P.linearization.symm.toContinuousLinearMap.comp (fderiv ℝ h v)) v := fun v hv =>
    (hasFDerivAt_id v).sub
      (P.linearization.symm.toContinuousLinearMap.hasFDerivAt.comp v (hdiff v hv).hasFDerivAt)
  have gbound : ∀ v ∈ closedBall P.root P.radius, ‖fderiv ℝ g v‖ ≤ 1 / 2 := fun v hv => by
    rw [(hg v hv).fderiv]
    exact P.derivative_close y hy v hv
  have step := (convex_closedBall P.root P.radius).norm_image_sub_le_of_norm_fderiv_le
    (fun v hv => (hg v hv).differentiableAt) gbound hβ hx
  have hz : h (B.value y) = 0 := B.equation y hy
  have eg : g x - g (B.value y) = (x - B.value y) - P.linearization.symm (h x) := by
    simp only [g, hz, map_zero, sub_zero]
    abel
  rw [eg] at step
  have tri : ‖x - B.value y‖ ≤
      ‖(x - B.value y) - P.linearization.symm (h x)‖ + ‖P.linearization.symm (h x)‖ := by
    calc ‖x - B.value y‖ =
          ‖((x - B.value y) - P.linearization.symm (h x)) + P.linearization.symm (h x)‖ := by
          rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hle : ‖x - B.value y‖ ≤ 1 / 2 * ‖x - B.value y‖ + ‖P.linearization.symm (h x)‖ :=
    tri.trans (add_le_add step le_rfl)
  change ‖x - B.value y‖ ≤ 2 * ‖P.linearization.symm (h x)‖
  linarith

section Graph

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The implicit graph of a branch whose equation is a field read along
linear parts. -/
def branchGraph {p q : ℕ} {P : RealRegularImplicitProblem p q} (Bb : RealOrdinaryBranch P)
    (A : Space p →L[ℝ] W) (Bl : Space q →L[ℝ] W) (F : W → Space q) (V : Set W) (hV : IsOpen V)
    (order : ℕ) (ho : 1 ≤ order) (hF : ContDiffOn ℝ order F V)
    (hfac : ∀ y x, P.equation (Fin.append y x) = F (A y + Bl x))
    (hmaps : ∀ y ∈ P.sourceDomain, A y + Bl (Bb.value y) ∈ V) :
    ImplicitGraph (Space p) (Space q) W where
  A := A
  B := Bl
  v := Bb.value
  F := F
  U := P.sourceDomain
  V := V
  order := order
  U_open := P.source_open
  V_open := hV
  F_smooth := hF
  v_smooth := Bb.smooth.of_le le_top
  maps := hmaps
  zero := fun y hy => by
    rw [← hfac]
    exact Bb.equation y hy
  jacobian := Bb.jacobian
  jacobian_eq := fun y hy => by
    rw [← Bb.actual_jacobian y hy]
    have e : (fun x => P.equation (Fin.append y x)) = fun x => F (A y + Bl x) := funext (hfac y)
    rw [e]
    have hFd : DifferentiableAt ℝ F (A y + Bl (Bb.value y)) :=
      ((hF.contDiffAt (hV.mem_nhds (hmaps y hy))).differentiableAt
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mp ho))
    exact ((hFd.hasFDerivAt.comp (Bb.value y) (Bl.hasFDerivAt.const_add (A y))).fderiv).symm

variable {E X W' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- An implicit graph read through linear maps that intertwine its linear
parts. -/
def pullGraph {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    (G : ImplicitGraph E₀ X W') (ho : 1 ≤ G.order) (SE : E →L[ℝ] E₀) (SW : W →L[ℝ] W')
    (A : E →L[ℝ] W) (Bl : X →L[ℝ] W) (hA : ∀ y, SW (A y) = G.A (SE y))
    (hB : ∀ x, SW (Bl x) = G.B x) :
    ImplicitGraph E X W where
  A := A
  B := Bl
  v := G.v ∘ SE
  F := G.F ∘ SW
  U := SE ⁻¹' G.U
  V := SW ⁻¹' G.V
  order := G.order
  U_open := G.U_open.preimage SE.continuous
  V_open := G.V_open.preimage SW.continuous
  F_smooth := G.F_smooth.comp SW.contDiff.contDiffOn (mapsTo_preimage _ _)
  v_smooth := G.v_smooth.comp SE.contDiff.contDiffOn (mapsTo_preimage _ _)
  maps := fun y hy => by
    show SW (A y + Bl (G.v (SE y))) ∈ G.V
    rw [map_add, hA, hB]
    exact G.maps _ hy
  zero := fun y hy => by
    show G.F (SW (A y + Bl (G.v (SE y)))) = 0
    rw [map_add, hA, hB]
    exact G.zero _ hy
  jacobian := fun y => G.jacobian (SE y)
  jacobian_eq := fun y hy => by
    have hp : SW (A y + Bl (G.v (SE y))) = G.A (SE y) + G.B (G.v (SE y)) := by
      rw [map_add, hA, hB]
    have hV : G.A (SE y) + G.B (G.v (SE y)) ∈ G.V := G.maps _ hy
    have hd : DifferentiableAt ℝ G.F (SW (A y + Bl (G.v (SE y)))) := by
      rw [hp]
      exact (G.F_smooth.contDiffAt (G.V_open.mem_nhds hV)).differentiableAt
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mp ho)
    have hc : fderiv ℝ (G.F ∘ SW) (A y + Bl (G.v (SE y))) =
        (fderiv ℝ G.F (SW (A y + Bl (G.v (SE y))))).comp SW :=
      (hd.hasFDerivAt.comp _ SW.hasFDerivAt).fderiv
    have hSB : SW.comp Bl = G.B := ContinuousLinearMap.ext hB
    show (fderiv ℝ (G.F ∘ SW) (A y + Bl ((G.v ∘ SE) y))).comp Bl = _
    rw [Function.comp_apply, hc, ContinuousLinearMap.comp_assoc, hSB, hp]
    exact G.jacobian_eq (SE y) hy

end Graph

section Insert

variable {n k q : ℕ}

/-- The source part of the graph insertion. -/
def graphSource (n k q : ℕ) : Space (n + k) →L[ℝ] Space ((n + q) + k) :=
  (graphInsert n k q).comp (srcIncl (n + k) q)

/-- The unknown part of the graph insertion. -/
def graphUnknown (n k q : ℕ) : Space q →L[ℝ] Space ((n + q) + k) :=
  (graphInsert n k q).comp (unkIncl (n + k) q)

theorem graphSource_add (y : Space (n + k)) (x : Space q) :
    graphSource n k q y + graphUnknown n k q x = realOrdinaryGraphInput y x := by
  rw [graphSource, graphUnknown, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← map_add, ← append_eq_add, graphInsert_append]

theorem graphSource_apply (y : Space (n + k)) :
    graphSource n k q y = realOrdinaryGraphInput y 0 := by
  rw [← graphSource_add y (0 : Space q), map_zero, add_zero]

theorem graphUnknown_apply (x : Space q) :
    graphUnknown n k q x = realOrdinaryGraphInput (0 : Space (n + k)) x := by
  rw [← graphSource_add (0 : Space (n + k)) x, map_zero, zero_add]

theorem select_graphSource {n' k' : ℕ} (σ : Fin n → Fin n') (τ : Fin k → Fin k')
    (y : Space (n' + k')) :
    select (passiveSigma σ q) τ (graphSource n' k' q y) = graphSource n k q (select σ τ y) := by
  rw [graphSource_apply, graphSource_apply, select_graphInput]

theorem select_graphUnknown {n' k' : ℕ} (σ : Fin n → Fin n') (τ : Fin k → Fin k') (x : Space q) :
    select (passiveSigma σ q) τ (graphUnknown n' k' q x) = graphUnknown n k q x := by
  rw [graphUnknown_apply, graphUnknown_apply, select_graphInput, map_zero]

end Insert

#print axioms branch_dist_le_residual
#print axioms branchGraph
#print axioms pullGraph
#print axioms select_graphSource
#print axioms select_graphUnknown

end Hilbert16.CleanRoom
