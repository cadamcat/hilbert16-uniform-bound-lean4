import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.AnalyticKernels
import Hilbert16.TerminalModels.ScalarDependence
import Hilbert16.TerminalModels.ScalarKernelUniqueness
/-! # Analytic dependence of one selected full-interval solution family -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set Metric Filter
open scoped Topology

/-- Local analytic dependence and actual solution uniqueness identify the
endpoint of a single selected family on its entire open input domain. -/
theorem analytic_scalar_endpoint_of_solutions (a : ℕ)
    (D : Set (Space a × ℝ × Space 1)) (hD : IsOpen D)
    (f : Space a × ℝ × Space 1 → Space 1) (hf : AnalyticOnNhd ℝ f D)
    (U : Set (Space (a + 1))) (hU : IsOpen U) (z : Space (a + 1) → ℝ → ℝ)
    (hinitial : ∀ x ∈ U, z x 0 = x (Fin.last a))
    (hroom : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (Fin.init x, t, fun _ => z x t) ∈ D)
    (hderiv : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (z x) (f (Fin.init x, t, fun _ => z x t) 0) t) :
    AnalyticOnNhd ℝ (fun x => z x 1) U := by
  intro x hx
  obtain ⟨F, hcenter, hinput, hstate, hfield⟩ := exists_analytic_scalar_flow a D hD f hf
    (Fin.init x) (z x) (hroom x hx) (hderiv x hx)
  have hrecover : Fin.snoc (Fin.init x) (z x 0) = x := by
    rw [hinitial x hx]
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Fin.init]
  rw [hrecover] at hcenter
  obtain ⟨ρ, hρ, hinside⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (F.domain_open.mem_nhds hcenter)
  let K := F.kernelOnBall (fun _ => .fieldParameter) x ρ hρ hinside
  have heq : (fun y => F.solution y 1) =ᶠ[𝓝 x] (fun y => z y 1) := by
    filter_upwards [hU.mem_nhds hx, Metric.ball_mem_nhds x hρ] with y hy hyball
    have hyK : y ∈ K.domain := hyball
    have hde (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (z y) (K.field (y, t, z y t)) t := by
      change HasDerivAt (z y) (F.field (y, t, z y t)) t
      rw [hfield]
      exact hderiv y hy t ht
    have hrm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        (y, t, z y t) ∈ K.stateDomain := by
      change (y, t, z y t) ∈ F.stateDomain
      rw [hstate]
      exact hroom y hy t ht
    have hstart : z y 0 = K.input y := by
      change z y 0 = F.input y
      rw [hinput]
      exact hinitial y hy
    exact scalar_kernel_transfer_eq K y hyK (z y) hde hrm hstart
  exact (F.endpoint_analytic x hcenter).congr heq

#print axioms analytic_scalar_endpoint_of_solutions

end Hilbert16.TerminalModels
