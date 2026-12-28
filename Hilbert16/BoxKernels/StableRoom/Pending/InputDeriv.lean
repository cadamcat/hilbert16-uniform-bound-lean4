import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.DampedMixed.Pending.FlowDeriv
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.Flows.ODEDependence
import Hilbert16.Preparation.Statements
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
import Hilbert16.TerminalModels.ScalarKernelUniqueness
import Hilbert16.TerminalModels.StableCoordinates
import Hilbert16.TerminalModels.StableRealField
noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Set Filter
open scoped Topology

/- Proof sketch (template: `AddRoom.exists_flow`, `AddRoom.transfer_input_deriv_ne` in
AdditiveKernel/Kernel.lean). Put `p₀ := Fin.init x₀`, `y₀ := x₀ (Fin.last _)`. The kernel
passage `s ↦ (fun _ => M.kernel.solution x₀ s)` solves `stableVectorField S` in
`stableVectorDomain S` with parameter `p₀` (`M.kernel.solution_room`, `solution_derivative`,
`StRoom.kernel_field_eq`, `kernel_stateDomain_iff`; `hasDerivAt_pi`). Apply
`Packages.analytic_ode_dependence_proof (S.ordinaryDimension + 1) 1 (stableVectorDomain S)
(stableVectorDomain_open S) (stableVectorField S) (analyticOnNhd_stableVectorField S) p₀ …` to get
`U, Φ`, and `flow_state_deriv_ne` gives `deriv (fun y => Φ ((p₀, fun _ => y), 1) 0) y₀ ≠ 0`.
Near `y₀`, `Fin.snoc p₀ y ∈ M.domain` (open, `Fin.snoc_init_self`) and `(p₀, fun _ => y) ∈ U`;
there `Φ ((p₀, fun _ => y), 1) 0 = M.kernel.transfer (Fin.snoc p₀ y)` by
`scalar_kernel_transfer_eq` (TerminalModels/ScalarKernelUniqueness.lean) applied to
`s ↦ Φ ((p₀, fun _ => y), s) 0` (`Fin.init_snoc`, `Fin.snoc_last`). Conclude with
`Filter.EventuallyEq.deriv_eq`. -/
/-- The transfer of a restricted stable kernel has nonzero derivative in the
input state. -/
theorem StRoom.transfer_input_deriv_ne {S : StableSpec} (M : StRoom S)
    {x₀ : Space (S.ordinaryDimension + 1 + 1)} (hx₀ : x₀ ∈ M.domain) :
    deriv (fun y => M.kernel.transfer (Fin.snoc (Fin.init x₀) y)) (x₀ (Fin.last _)) ≠ 0 := by
  set p₀ : Space (S.ordinaryDimension + 1) := Fin.init x₀ with hp₀
  set y₀ : ℝ := x₀ (Fin.last _) with hy₀
  have hroom : ∀ t ∈ Icc (0 : ℝ) 1,
      (p₀, t, fun _ : Fin 1 => M.kernel.solution x₀ t) ∈ stableVectorDomain S := by
    intro t ht
    rw [hp₀, ← M.kernel_stateDomain_iff]
    exact M.kernel.solution_room x₀ hx₀ t ht
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s (_ : Fin 1) => M.kernel.solution x₀ s)
        (stableVectorField S (p₀, t, fun _ : Fin 1 => M.kernel.solution x₀ t)) t := by
    intro t ht
    rw [hasDerivAt_pi]
    intro _
    have hsol := M.kernel.solution_derivative x₀ hx₀ t ht
    rw [M.kernel_field_eq, ← hp₀] at hsol
    exact hsol
  obtain ⟨U, Φ, hU, hbase, hΦ, hinit, hode⟩ :=
    Packages.analytic_ode_dependence_proof (S.ordinaryDimension + 1) 1 (stableVectorDomain S)
      (stableVectorDomain_open S) (stableVectorField S) (analyticOnNhd_stableVectorField S) p₀
      (fun s _ => M.kernel.solution x₀ s) hroom hderiv
  have hbase' : (p₀, fun _ : Fin 1 => y₀) ∈ U := by
    have hsol0 : M.kernel.solution x₀ 0 = y₀ := by
      rw [M.kernel.solution_initial x₀ hx₀, M.kernel_input, hy₀]
    simpa [hsol0] using hbase
  have hne := flow_state_deriv_ne (stableVectorDomain S) (stableVectorField S)
    (analyticOnNhd_stableVectorField S) U Φ hU hΦ hinit hode p₀ y₀ hbase'
  have hcU : Continuous fun y : ℝ => (p₀, fun _ : Fin 1 => y) :=
    continuous_const.prodMk (continuous_pi fun _ => continuous_id)
  have hcD : Continuous fun y : ℝ =>
      (Fin.snoc p₀ y : Space (S.ordinaryDimension + 1 + 1)) := by
    refine continuous_pi fun j => ?_
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]
      exact continuous_id
    · simp only [Fin.snoc_castSucc]
      exact continuous_const
  have hself : Fin.snoc p₀ y₀ = x₀ := by
    rw [hp₀, hy₀]
    exact Fin.snoc_init_self _
  have hUnear : ∀ᶠ y in 𝓝 y₀, (p₀, fun _ : Fin 1 => y) ∈ U :=
    hcU.continuousAt.preimage_mem_nhds (hU.mem_nhds hbase')
  have hDnear : ∀ᶠ y in 𝓝 y₀, Fin.snoc p₀ y ∈ M.domain :=
    hcD.continuousAt.preimage_mem_nhds (M.domain_open.mem_nhds (hself.symm ▸ hx₀))
  have hev : ∀ᶠ y in 𝓝 y₀,
      (p₀, fun _ : Fin 1 => y) ∈ U ∧ Fin.snoc p₀ y ∈ M.domain :=
    hUnear.and hDnear
  have hloc : (fun y => Φ ((p₀, fun _ : Fin 1 => y), 1) 0) =ᶠ[𝓝 y₀]
      fun y => M.kernel.transfer (Fin.snoc p₀ y) := by
    filter_upwards [hev] with y hy
    obtain ⟨hyU, hyD⟩ := hy
    refine (scalar_kernel_transfer_eq M.kernel (Fin.snoc p₀ y) hyD
      (fun s => Φ ((p₀, fun _ => y), s) 0) ?_ ?_ ?_).symm
    · intro s hs
      have hpi := hasDerivAt_pi.mp (hode p₀ (fun _ => y) hyU s hs).2 0
      have hfeq : (stableVectorField S (p₀, s, Φ ((p₀, fun _ => y), s))) 0 =
          M.kernel.field (Fin.snoc p₀ y, s, Φ ((p₀, fun _ => y), s) 0) := by
        rw [M.kernel_field_eq, Fin.init_snoc]
        unfold stableVectorField stableJointArgument
        rfl
      rw [hfeq] at hpi
      exact hpi
    · intro s hs
      have hmem := (hode p₀ (fun _ => y) hyU s hs).1
      simp only [M.kernel_stateDomain_iff, Fin.init_snoc, stableVectorDomain,
        stableJointArgument] at hmem ⊢
      exact hmem
    · have hΦ0 : Φ ((p₀, fun _ : Fin 1 => y), 0) = fun _ : Fin 1 => y :=
        hinit p₀ (fun _ => y) hyU
      rw [show Φ ((p₀, fun _ => y), 0) 0 = y from congrFun hΦ0 0, M.kernel_input,
        Fin.snoc_last]
  have hderiv_eq : deriv (fun y => M.kernel.transfer (Fin.snoc p₀ y)) y₀ ≠ 0 := by
    rw [← hloc.deriv_eq]
    exact hne
  simpa [hp₀, hy₀] using hderiv_eq

end Hilbert16.BoxKernels
