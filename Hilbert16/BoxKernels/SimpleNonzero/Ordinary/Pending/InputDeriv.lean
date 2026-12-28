import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.DampedMixed.Pending.FlowDeriv
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Room
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Center
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Spec
import Hilbert16.Flows.ODEDependence
import Hilbert16.Preparation.Statements
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
import Hilbert16.TerminalModels.AnalyticKernels
import Hilbert16.TerminalModels.ScalarDependence
import Hilbert16.TerminalModels.ScalarKernelUniqueness
import Hilbert16.TerminalModels.StableCoordinates
import Hilbert16.TerminalModels.StableRealField
noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/- The stable vector field and its domain read only the scalar state coordinate. -/
private theorem stableVector_state0 {S : StableSpec} {p : Space (S.ordinaryDimension + 1)}
    {t : ℝ} {v w : Space 1} (hvw : v 0 = w 0) :
    ((p, t, v) ∈ stableVectorDomain S ↔ (p, t, w) ∈ stableVectorDomain S) ∧
      stableVectorField S (p, t, v) = stableVectorField S (p, t, w) := by
  constructor
  · simp only [stableVectorDomain, Set.mem_ofPred_eq, stableJointArgument]
    dsimp
    rw [hvw]
  · ext i
    simp only [stableVectorField, stableJointArgument]
    dsimp
    rw [hvw]

/- Proof sketch (template: `AddRoom.transfer_input_deriv_ne`, AdditiveKernel/Kernel.lean). With
`p₀ = Fin.init x₀`, `y₀ = x₀ (Fin.last _)`, the passage `s ↦ fun _ => M.sol x₀ s` solves
`stableVectorField (nzStableSpec Fm hlam rev C)` in `stableVectorDomain` (`OrdRoom.sol_spec`,
`hasDerivAt_pi`). `Packages.analytic_ode_dependence_proof` gives a flow `Φ` on an open `U ∋ (p₀, x₀ last)`
(`Fin.snoc_init_self`), and `flow_state_deriv_ne` gives `deriv (fun y => Φ ((p₀, fun _ => y), 1) 0) y₀ ≠ 0`.
Near `y₀`, `Fin.snoc p₀ y ∈ M.domain` (open) and the passages agree:
`M.sol (Fin.snoc p₀ y) 1 = Φ ((p₀, fun _ => y), 1) 0` by `scalar_kernel_transfer_eq` applied to the
kernel `M.flow.kernelOnBall` of a small ball around `Fin.snoc p₀ y` inside `M.domain`, or directly by
ODE uniqueness (`ODE_solution_unique_of_mem_Icc_right`, the field being analytic, hence locally
Lipschitz, on the open state domain); `Fin.init_snoc`, `Fin.snoc_last`. Conclude with
`Filter.EventuallyEq.deriv_eq`. -/
/-- The transfer of an ordinary room has nonzero derivative in the input state. -/
theorem OrdRoom.transfer_input_deriv_ne {Fm : SimpleNonzeroForm N} {hlam : N.clockPower ≠ 0}
    {rev : Bool} {C : StCenter Fm hlam} (M : OrdRoom Fm hlam rev C)
    {x₀ : Space (StDim N + 1 + 1)} (hx₀ : x₀ ∈ M.domain) :
    deriv (fun y => M.sol (Fin.snoc (Fin.init x₀) y) 1) (x₀ (Fin.last _)) ≠ 0 := by
  set S := nzStableSpec Fm hlam rev C
  set p₀ : Space (StDim N + 1) := Fin.init x₀
  set y₀ : ℝ := x₀ (Fin.last _)
  obtain ⟨hs0, hs⟩ := M.sol_spec hx₀
  have hroom : ∀ t ∈ Icc (0 : ℝ) 1,
      (p₀, t, fun _ : Fin 1 => M.sol x₀ t) ∈ stableVectorDomain S :=
    fun t ht => (hs t ht).1
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s (_ : Fin 1) => M.sol x₀ s)
        (stableVectorField S (p₀, t, fun _ : Fin 1 => M.sol x₀ t)) t := by
    intro t ht
    refine hasDerivAt_pi.mpr ?_
    intro i
    fin_cases i
    exact (hs t ht).2
  obtain ⟨U, Φ, hU, hbase, hΦ, hinit, hode⟩ :=
    Packages.analytic_ode_dependence_proof (StDim N + 1) 1 (stableVectorDomain S)
      (stableVectorDomain_open S) (stableVectorField S) (analyticOnNhd_stableVectorField S)
      p₀ (fun s (_ : Fin 1) => M.sol x₀ s) hroom hderiv
  have hbase' : (p₀, fun _ : Fin 1 => y₀) ∈ U := by
    have hz0 : (fun _ : Fin 1 => M.sol x₀ 0) = fun _ : Fin 1 => y₀ := by
      funext i
      fin_cases i
      rw [hs0]
    simpa [hz0] using hbase
  have hne := flow_state_deriv_ne (stableVectorDomain S) (stableVectorField S)
    (analyticOnNhd_stableVectorField S) U Φ hU hΦ hinit hode p₀ y₀ hbase'
  have hsnoc : Continuous (fun y : ℝ => (Fin.snoc p₀ y : Space (StDim N + 1 + 1))) :=
    continuous_pi fun j => by
      cases j using Fin.lastCases with
      | last =>
        simpa only [Fin.snoc_last] using (continuous_id' : Continuous fun y : ℝ => y)
      | cast i =>
        simpa [Fin.snoc_castSucc] using (continuous_const : Continuous fun _ : ℝ => p₀ i)
  have hcU : Continuous fun y : ℝ => (p₀, fun _ : Fin 1 => y) :=
    continuous_const.prodMk (continuous_pi fun _ => continuous_id)
  have hself : Fin.snoc p₀ y₀ = x₀ := Fin.snoc_init_self x₀
  have hev : ∀ᶠ y in 𝓝 y₀,
      (p₀, fun _ : Fin 1 => y) ∈ U ∧ Fin.snoc p₀ y ∈ M.domain :=
    Filter.Eventually.and
      (hcU.continuousAt.preimage_mem_nhds (hU.mem_nhds hbase'))
      (hsnoc.continuousAt.preimage_mem_nhds (M.domain_open.mem_nhds (hself.symm ▸ hx₀)))
  have hloc : (fun y => Φ ((p₀, fun _ : Fin 1 => y), 1) 0) =ᶠ[𝓝 y₀]
      fun y => M.sol (Fin.snoc p₀ y) 1 := by
    filter_upwards [hev] with y hy
    obtain ⟨hyU, hyD⟩ := hy
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp M.domain_open _ hyD
    let K := M.flow.kernelOnBall (fun _ => ArgumentRole.fieldParameter) (Fin.snoc p₀ y) (ρ / 2)
      (by linarith) ((closedBall_subset_ball (by linarith)).trans hball)
    have hmem : Fin.snoc p₀ y ∈ K.domain := mem_ball_self (by linarith)
    let z : ℝ → ℝ := fun s => Φ ((p₀, fun _ : Fin 1 => y), s) 0
    have hz (s : ℝ) (hs' : s ∈ Icc (0 : ℝ) 1) : HasDerivAt z (K.field (Fin.snoc p₀ y, s, z s)) s := by
      have hsc := hasDerivAt_pi.mp (hode p₀ (fun _ : Fin 1 => y) hyU s hs').2 (0 : Fin 1)
      have hvw : (fun _ : Fin 1 => z s) 0 = Φ ((p₀, fun _ : Fin 1 => y), s) 0 := rfl
      have hfeq : K.field (Fin.snoc p₀ y, s, z s) =
          stableVectorField S (p₀, s, Φ ((p₀, fun _ : Fin 1 => y), s)) 0 := by
        change stableVectorField S (scalarState (StDim N + 1) (Fin.snoc p₀ y, s, z s)) 0 = _
        simp only [scalarState, Fin.init_snoc]
        exact congrFun (stableVector_state0 hvw).2 0
      exact hfeq.symm ▸ hsc
    have hrm (s : ℝ) (hs' : s ∈ Icc (0 : ℝ) 1) :
        (Fin.snoc p₀ y, s, z s) ∈ K.stateDomain := by
      change scalarState (StDim N + 1) (Fin.snoc p₀ y, s, z s) ∈ stableVectorDomain S
      simp only [scalarState, Fin.init_snoc]
      have hvw : (fun _ : Fin 1 => z s) 0 = Φ ((p₀, fun _ : Fin 1 => y), s) 0 := rfl
      exact (stableVector_state0 hvw).1.mpr (hode p₀ (fun _ : Fin 1 => y) hyU s hs').1
    have hstart : z 0 = K.input (Fin.snoc p₀ y) := by
      have h0 : Φ ((p₀, fun _ : Fin 1 => y), 0) = fun _ => y :=
        hinit p₀ (fun _ : Fin 1 => y) hyU
      have hleft : z 0 = y := by
        change Φ ((p₀, fun _ : Fin 1 => y), 0) 0 = y
        rw [h0]
      rw [hleft]
      change y = (Fin.snoc p₀ y : Space (StDim N + 1 + 1)) (Fin.last (StDim N + 1))
      simp [Fin.snoc_last]
    have htr := scalar_kernel_transfer_eq K (Fin.snoc p₀ y) hmem z hz hrm hstart
    have htransfer : K.transfer (Fin.snoc p₀ y) = M.sol (Fin.snoc p₀ y) 1 := rfl
    rw [← htransfer]
    exact htr.symm
  rw [← hloc.deriv_eq]
  exact hne

end Hilbert16.BoxKernels
