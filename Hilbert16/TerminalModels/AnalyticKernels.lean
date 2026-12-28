import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
/-! # Ordinary kernels on smaller analytic argument balls -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set Filter Metric
open scoped Topology

/-- A scalar solution family on a larger open argument domain. -/
structure AnalyticScalarFlow (a : ℕ) where
  domain : Set (Space a)
  domain_open : IsOpen domain
  stateDomain : Set (Space a × ℝ × ℝ)
  stateDomain_open : IsOpen stateDomain
  field : Space a × ℝ × ℝ → ℝ
  field_analytic : AnalyticOnNhd ℝ field stateDomain
  input : Space a → ℝ
  input_analytic : AnalyticOnNhd ℝ input domain
  solution : Space a → ℝ → ℝ
  initial : ∀ p ∈ domain, solution p 0 = input p
  room : ∀ p ∈ domain, ∀ t ∈ Icc (0 : ℝ) 1,
    (p, t, solution p t) ∈ stateDomain
  derivative : ∀ p ∈ domain, ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivAt (solution p) (field (p, t, solution p t)) t
  endpoint_analytic : AnalyticOnNhd ℝ (fun p => solution p 1) domain

/-- A positive margin for each independent coordinate makes a smaller ball
complete for sequences whose margins have positive lower bounds. -/
def AnalyticScalarFlow.kernelOnBall {a : ℕ} (F : AnalyticScalarFlow a)
    (role : Fin a → ArgumentRole) (center : Space a) (r : ℝ) (hr : 0 < r)
    (hroom : closedBall center r ⊆ F.domain) : ScalarKernel a where
  kind := .ordinary
  role := role
  domain := ball center r
  domain_open := isOpen_ball
  marginCount := a
  margin := fun j p => r ^ 2 - (p j - center j) ^ 2
  margin_analytic := by
    intro j
    have hcoord : AnalyticOnNhd ℝ (fun p : Space a => p j - center j) (ball center r) :=
      ((ContinuousLinearMap.proj j : Space a →L[ℝ] ℝ).analyticOnNhd _).sub
        analyticOnNhd_const
    exact analyticOnNhd_const.sub (hcoord.pow 2)
  margin_positive := by
    intro p hp j
    have hlt : |p j - center j| < r := by
      exact (Real.dist_eq (p j) (center j)) ▸
        ((dist_le_pi_dist p center j).trans_lt hp)
    have hs := (sq_lt_sq₀ (abs_nonneg (p j - center j)) hr.le).mpr hlt
    nlinarith [sq_abs (p j - center j)]
  positive_margin_complete := by
    intro p b hp hlim hmargin
    apply (dist_pi_lt_iff hr).mpr
    intro j
    obtain ⟨c, hc, hbound⟩ := hmargin j
    have hcont : Continuous (fun x : Space a => r ^ 2 - (x j - center j) ^ 2) := by
      fun_prop
    have hle : c ≤ r ^ 2 - (b j - center j) ^ 2 :=
      ge_of_tendsto (hcont.continuousAt.tendsto.comp hlim)
        (Eventually.of_forall hbound)
    rw [Real.dist_eq]
    have hs : (b j - center j) ^ 2 < r ^ 2 := by linarith
    exact (sq_lt_sq₀ (abs_nonneg _) hr.le).mp (by simpa only [sq_abs] using hs)
  stateDomain := F.stateDomain
  stateDomain_open := F.stateDomain_open
  field := F.field
  field_analytic := F.field_analytic
  input := F.input
  input_analytic := F.input_analytic.mono (ball_subset_closedBall.trans hroom)
  solution := F.solution
  solution_initial := fun p hp => F.initial p (hroom (ball_subset_closedBall hp))
  solution_room := fun p hp => F.room p (hroom (ball_subset_closedBall hp))
  solution_derivative := fun p hp => F.derivative p (hroom (ball_subset_closedBall hp))
  transfer := fun p => F.solution p 1
  transfer_identity := fun _ _ => rfl
  transfer_analytic := F.endpoint_analytic.mono (ball_subset_closedBall.trans hroom)

/-- The larger solution family supplies an analytic extension at the entire
closure of the smaller argument ball. -/
def AnalyticScalarFlow.ordinaryExtension {a : ℕ} (F : AnalyticScalarFlow a)
    (role : Fin a → ArgumentRole) (center : Space a) (r : ℝ) (hr : 0 < r)
    (hroom : closedBall center r ⊆ F.domain) :
    OrdinaryKernelExtension (F.kernelOnBall role center r hr hroom) where
  bounded := isBounded_ball
  domain := F.domain
  domain_open := F.domain_open
  closure_inside := (closure_ball_subset_closedBall).trans hroom
  extension := fun p => F.solution p 1
  analytic := F.endpoint_analytic
  identity := fun _ _ => rfl

#print axioms AnalyticScalarFlow.kernelOnBall
#print axioms AnalyticScalarFlow.ordinaryExtension

end Hilbert16.TerminalModels
