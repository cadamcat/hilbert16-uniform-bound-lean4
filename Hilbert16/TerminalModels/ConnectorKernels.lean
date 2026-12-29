import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Terminal.Expressions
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

end Hilbert16.TerminalModels
