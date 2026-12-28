import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.TerminalModels.AnalyticKernels
import Hilbert16.TerminalModels.ScalarDependence
/-! # Ordinary kernels for polynomial numerator and denominator coefficients -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set Metric
open scoped Topology

abbrev ConnectorIndex (d : ℕ) := Fin 2 × Fin (d + 1) × Fin (d + 1)

abbrev connectorDimension (d : ℕ) := Fintype.card (ConnectorIndex d)

def connectorPolynomial (d : ℕ) (side : Fin 2)
    (p : Space (connectorDimension d)) (s z : ℝ) : ℝ :=
  ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
    p (Fintype.equivFin (ConnectorIndex d) (side, i, j)) * s ^ (i : ℕ) * z ^ (j : ℕ)

def connectorDenominator (d : ℕ) (x : Space (connectorDimension d) × ℝ × Space 1) : ℝ :=
  1 + connectorPolynomial d 0 x.1 x.2.1 (x.2.2 0)

def connectorNumerator (d : ℕ) (x : Space (connectorDimension d) × ℝ × Space 1) : ℝ :=
  connectorPolynomial d 1 x.1 x.2.1 (x.2.2 0)

def connectorField (d : ℕ) (x : Space (connectorDimension d) × ℝ × Space 1) : Space 1 :=
  fun _ => connectorNumerator d x / connectorDenominator d x

theorem connectorPolynomial_analytic (d : ℕ) (side : Fin 2)
    (x : Space (connectorDimension d) × ℝ × Space 1) :
    AnalyticAt ℝ
      (fun y : Space (connectorDimension d) × ℝ × Space 1 =>
        connectorPolynomial d side y.1 y.2.1 (y.2.2 0)) x := by
  unfold connectorPolynomial
  apply Finset.analyticAt_fun_sum
  intro i hi
  apply Finset.analyticAt_fun_sum
  intro j hj
  have hp : AnalyticAt ℝ (fun y : Space (connectorDimension d) × ℝ × Space 1 =>
      y.1 (Fintype.equivFin (ConnectorIndex d) (side, i, j))) x :=
    ((ContinuousLinearMap.proj
      (Fintype.equivFin (ConnectorIndex d) (side, i, j)) :
      Space (connectorDimension d) →L[ℝ] ℝ).analyticAt x.1).comp analyticAt_fst
  have hs : AnalyticAt ℝ (fun y : Space (connectorDimension d) × ℝ × Space 1 => y.2.1) x :=
    analyticAt_fst.comp analyticAt_snd
  have hz : AnalyticAt ℝ (fun y : Space (connectorDimension d) × ℝ × Space 1 => y.2.2 0) x :=
    analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_snd) 0
  exact (hp.mul (hs.pow (i : ℕ))).mul (hz.pow (j : ℕ))

theorem connectorDenominator_analytic (d : ℕ)
    (x : Space (connectorDimension d) × ℝ × Space 1) :
    AnalyticAt ℝ (connectorDenominator d) x :=
  analyticAt_const.add (connectorPolynomial_analytic d 0 x)

theorem connectorNumerator_analytic (d : ℕ)
    (x : Space (connectorDimension d) × ℝ × Space 1) :
    AnalyticAt ℝ (connectorNumerator d) x :=
  connectorPolynomial_analytic d 1 x

/-- A fixed degree fixes a single independent ordinary kernel near the zero
numerator and constant-one denominator. -/
structure PolynomialConnectorKernel (d : ℕ) where
  radius : ℝ
  radius_positive : 0 < radius
  kernel : ScalarKernel (connectorDimension d + 1)
  domain : kernel.domain = ball 0 radius
  input : kernel.input = fun x => x (Fin.last (connectorDimension d))
  stateDomain : kernel.stateDomain =
    scalarState (connectorDimension d) ⁻¹' {x | connectorDenominator d x ≠ 0}
  field : kernel.field = fun x => connectorField d (scalarState (connectorDimension d) x) 0
  ordinary : OrdinaryKernelExtension kernel
  operation : BoundedAnalyticOperation (connectorDimension d + 1)
  operation_center : operation.center = 0
  operation_radius : operation.radius = radius
  operation_identity : ∀ x, operation.value x = kernel.transfer x

theorem polynomial_connector_kernel (d : ℕ) : Nonempty (PolynomialConnectorKernel d) := by
  let a := connectorDimension d
  let D := {x : Space a × ℝ × Space 1 | connectorDenominator d x ≠ 0}
  have hD : IsOpen D := (isOpen_ne : IsOpen {y : ℝ | y ≠ 0}).preimage
    (continuous_iff_continuousAt.mpr fun x => (connectorDenominator_analytic d x).continuousAt)
  have hf : AnalyticOnNhd ℝ (connectorField d) D := by
    intro x hx
    exact AnalyticAt.pi fun _ =>
      (connectorNumerator_analytic d x).div (connectorDenominator_analytic d x) hx
  have hroom : ∀ t ∈ Icc (0 : ℝ) 1,
      ((0 : Space a), t, fun _ : Fin 1 => (0 : ℝ)) ∈ D := by
    intro t ht
    simp [D, connectorDenominator, connectorPolynomial]
  have hz : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun _ : ℝ => (0 : ℝ))
        (connectorField d ((0 : Space a), t, fun _ : Fin 1 => (0 : ℝ)) 0) t := by
    intro t ht
    simpa [connectorField, connectorNumerator, connectorPolynomial] using
      (hasDerivAt_const t (0 : ℝ))
  obtain ⟨F, hcenter, hinput, hstate, hfield⟩ :=
    exists_analytic_scalar_flow a D hD (connectorField d) hf 0 (fun _ => 0) hroom hz
  have hzero : Fin.snoc (0 : Space a) (0 : ℝ) = (0 : Space (a + 1)) := by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
  rw [hzero] at hcenter
  obtain ⟨r, hr, hinside⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (F.domain_open.mem_nhds hcenter)
  let role : Fin (a + 1) → ArgumentRole :=
    fun j => if j = Fin.last a then .inputState else .fieldParameter
  have hhalf : 0 < r / 2 := half_pos hr
  have hhalfinside : closedBall (0 : Space (a + 1)) (r / 2) ⊆ F.domain :=
    (closedBall_subset_closedBall (by linarith only [hr])).trans hinside
  let K := F.kernelOnBall role 0 (r / 2) hhalf hhalfinside
  exact ⟨{
    radius := r / 2
    radius_positive := hhalf
    kernel := K
    domain := rfl
    input := hinput
    stateDomain := hstate
    field := hfield
    ordinary := F.ordinaryExtension role 0 (r / 2) hhalf hhalfinside
    operation := {
      center := 0
      radius := r / 2
      radius_positive := hhalf
      value := fun p => F.solution p 1
      analytic := by
        rw [show 2 * (r / 2) = r by ring]
        exact F.endpoint_analytic.mono (ball_subset_closedBall.trans hinside) }
    operation_center := rfl
    operation_radius := rfl
    operation_identity := fun _ => rfl }⟩

#print axioms polynomial_connector_kernel

end Hilbert16.TerminalModels
