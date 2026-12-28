import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.TerminalModels.ConnectorKernels
import Hilbert16.TerminalModels.ConnectorNormalization
import Hilbert16.TerminalModels.EndpointFlows
import Hilbert16.TerminalModels.FieldCoordinates
import Hilbert16.TerminalModels.NormalizationAnalytic
/-! # Analytic argument graphs for polynomial connectors -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set Filter
open scoped Topology

theorem analyticAt_positive_sqrt {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  apply (((analyticAt_log hx).mul (analyticAt_const (v := (1 / 2 : ℝ)))).rexp).congr
  filter_upwards [eventually_gt_nhds hx] with y hy
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]
  rfl

def connectorParameters (d : ℕ) (x : Space (connectorDimension d + 4)) :
    Space (connectorDimension d) := fun i => x (Fin.castAdd 4 i)

def connectorEndpoints (d : ℕ) (x : Space (connectorDimension d + 4)) : Space 4 :=
  fun i => x (Fin.natAdd (connectorDimension d) i)

def connectorLeftClock (d : ℕ) (horizontal : Bool) (x : Space (connectorDimension d + 4)) : ℝ :=
  physicalClock horizontal (leftEndpoint (connectorEndpoints d x))

def connectorLeftState (d : ℕ) (horizontal : Bool) (x : Space (connectorDimension d + 4)) : ℝ :=
  physicalClock (!horizontal) (leftEndpoint (connectorEndpoints d x))

def connectorDelta (d : ℕ) (horizontal : Bool) (x : Space (connectorDimension d + 4)) : ℝ :=
  physicalClock horizontal (rightEndpoint (connectorEndpoints d x)) - connectorLeftClock d horizontal x

def connectorRadius (d : ℕ) (horizontal : Bool) (sign : ℝ)
    (x : Space (connectorDimension d + 4)) : ℝ := Real.sqrt (sign * connectorDelta d horizontal x)

def connectorVelocity (d : ℕ) (horizontal : Bool) (x : Space (connectorDimension d + 4)) : ℝ :=
  coefficientPolynomial d (clockCoefficientArray d (connectorParameters d x) horizontal)
    (connectorLeftClock d horizontal x) (connectorLeftState d horizontal x)

def connectorArguments (d : ℕ) (horizontal : Bool) (sign : ℝ)
    (x : Space (connectorDimension d + 4)) : Space (connectorDimension d + 1) :=
  Fin.snoc (normalizedConnectorCoefficients d
    (clockCoefficientArray d (connectorParameters d x) horizontal)
    (stateCoefficientArray d (connectorParameters d x) horizontal)
    (connectorLeftClock d horizontal x) (connectorLeftState d horizontal x)
    sign (connectorRadius d horizontal sign x)) 0

def connectorCoordinateRoom (d : ℕ) (horizontal : Bool) (sign : ℝ) :
    Set (Space (connectorDimension d + 4)) :=
  {x | 0 < sign * connectorDelta d horizontal x ∧ connectorVelocity d horizontal x ≠ 0}

theorem connectorParameters_analytic (d : ℕ) (x : Space (connectorDimension d + 4)) :
    AnalyticAt ℝ (connectorParameters d) x :=
  AnalyticAt.pi fun i => (ContinuousLinearMap.proj (Fin.castAdd 4 i) :
    Space (connectorDimension d + 4) →L[ℝ] ℝ).analyticAt x

theorem connectorEndpoints_analytic (d : ℕ) (x : Space (connectorDimension d + 4)) :
    AnalyticAt ℝ (connectorEndpoints d) x :=
  AnalyticAt.pi fun i => (ContinuousLinearMap.proj (Fin.natAdd (connectorDimension d) i) :
    Space (connectorDimension d + 4) →L[ℝ] ℝ).analyticAt x

theorem connectorLeftClock_analytic (d : ℕ) (horizontal : Bool)
    (x : Space (connectorDimension d + 4)) : AnalyticAt ℝ (connectorLeftClock d horizontal) x := by
  cases horizontal
  · change AnalyticAt ℝ (fun y => connectorEndpoints d y 1) x
    exact analyticAt_pi_iff.mp (connectorEndpoints_analytic d x) 1
  · change AnalyticAt ℝ (fun y => connectorEndpoints d y 0) x
    exact analyticAt_pi_iff.mp (connectorEndpoints_analytic d x) 0

theorem connectorLeftState_analytic (d : ℕ) (horizontal : Bool)
    (x : Space (connectorDimension d + 4)) : AnalyticAt ℝ (connectorLeftState d horizontal) x := by
  exact connectorLeftClock_analytic d (!horizontal) x

theorem connectorDelta_analytic (d : ℕ) (horizontal : Bool)
    (x : Space (connectorDimension d + 4)) : AnalyticAt ℝ (connectorDelta d horizontal) x := by
  have hright : AnalyticAt ℝ (fun y => physicalClock horizontal
      (rightEndpoint (connectorEndpoints d y))) x := by
    cases horizontal
    · simpa [rightEndpoint, physicalClock] using
        analyticAt_pi_iff.mp (connectorEndpoints_analytic d x) 3
    · simpa [rightEndpoint, physicalClock] using
        analyticAt_pi_iff.mp (connectorEndpoints_analytic d x) 2
  exact hright.sub (connectorLeftClock_analytic d horizontal x)

theorem connectorArray_analytic (d : ℕ) (horizontal : Bool)
    (x : Space (connectorDimension d + 4)) (i j : Fin (d + 1)) :
    AnalyticAt ℝ (fun y => clockCoefficientArray d (connectorParameters d y) horizontal i j) x ∧
    AnalyticAt ℝ (fun y => stateCoefficientArray d (connectorParameters d y) horizontal i j) x := by
  cases horizontal <;> constructor <;>
    exact analyticAt_pi_iff.mp (connectorParameters_analytic d x) _

theorem connectorVelocity_analytic (d : ℕ) (horizontal : Bool)
    (x : Space (connectorDimension d + 4)) : AnalyticAt ℝ (connectorVelocity d horizontal) x :=
  coefficientPolynomial_analytic _ _ _ x (fun i j => (connectorArray_analytic d horizontal x i j).1)
    (connectorLeftClock_analytic d horizontal x) (connectorLeftState_analytic d horizontal x)

theorem connectorCoordinateRoom_open (d : ℕ) (horizontal : Bool) (sign : ℝ) :
    IsOpen (connectorCoordinateRoom d horizontal sign) := by
  apply IsOpen.inter
  · exact isOpen_lt continuous_const ((continuous_const.mul
      (continuous_iff_continuousAt.mpr fun x => (connectorDelta_analytic d horizontal x).continuousAt)))
  · exact isOpen_ne_fun
      (continuous_iff_continuousAt.mpr fun x => (connectorVelocity_analytic d horizontal x).continuousAt)
      continuous_const

theorem connectorRadius_analytic (d : ℕ) (horizontal : Bool) (sign : ℝ)
    (x : Space (connectorDimension d + 4))
    (hx : 0 < sign * connectorDelta d horizontal x) :
    AnalyticAt ℝ (connectorRadius d horizontal sign) x :=
  AnalyticAt.comp (g := Real.sqrt) (f := fun y => sign * connectorDelta d horizontal y)
    (analyticAt_positive_sqrt hx) (analyticAt_const.mul (connectorDelta_analytic d horizontal x))

theorem connectorArguments_analytic (d : ℕ) (horizontal : Bool) (sign : ℝ)
    (x : Space (connectorDimension d + 4)) (hx : x ∈ connectorCoordinateRoom d horizontal sign) :
    AnalyticAt ℝ (connectorArguments d horizontal sign) x := by
  have hcoeff := normalizedConnector_analytic
    (fun i j y => clockCoefficientArray d (connectorParameters d y) horizontal i j)
    (fun i j y => stateCoefficientArray d (connectorParameters d y) horizontal i j)
    (connectorLeftClock d horizontal) (connectorLeftState d horizontal) (fun _ => sign)
    (connectorRadius d horizontal sign) x
    (fun i j => (connectorArray_analytic d horizontal x i j).1)
    (fun i j => (connectorArray_analytic d horizontal x i j).2)
    (connectorLeftClock_analytic d horizontal x) (connectorLeftState_analytic d horizontal x)
    analyticAt_const (connectorRadius_analytic d horizontal sign x hx.1) hx.2
  apply AnalyticAt.pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [connectorArguments] using (analyticAt_const (v := (0 : ℝ)) (x := x))
  · simpa [connectorArguments] using analyticAt_pi_iff.mp hcoeff j

def connectorBase (d : ℕ) (K : PolynomialConnectorKernel d) (horizontal : Bool) (sign : ℝ) :
    Set (Space (connectorDimension d + 4)) :=
  connectorCoordinateRoom d horizontal sign ∩ (connectorArguments d horizontal sign) ⁻¹' K.kernel.domain

theorem connectorBase_open (d : ℕ) (K : PolynomialConnectorKernel d) (horizontal : Bool) (sign : ℝ) :
    IsOpen (connectorBase d K horizontal sign) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  filter_upwards [(connectorCoordinateRoom_open d horizontal sign).mem_nhds hx.1,
    (connectorArguments_analytic d horizontal sign x hx.1).continuousAt
      (K.kernel.domain_open.mem_nhds hx.2)] with y hy₁ hy₂
  exact ⟨hy₁, hy₂⟩

def connectorArgumentGraph (d : ℕ) (K : PolynomialConnectorKernel d) (horizontal : Bool) (sign : ℝ) :
    RegularGraph (connectorDimension d + 4) (connectorDimension d + 1) :=
  Classical.choose (Packages.finite_jet_graphs_proof _ _ (connectorBase d K horizontal sign)
    (connectorBase_open d K horizontal sign)
    (fun j x => connectorArguments d horizontal sign x j)
    (fun j x hx => analyticAt_pi_iff.mp (connectorArguments_analytic d horizontal sign x hx.1) j)
    (fun _ => []))

theorem connectorArgumentGraph_base (d : ℕ) (K : PolynomialConnectorKernel d)
    (horizontal : Bool) (sign : ℝ) :
    (connectorArgumentGraph d K horizontal sign).base = connectorBase d K horizontal sign :=
  (Classical.choose_spec (Packages.finite_jet_graphs_proof _ _ _
    (connectorBase_open d K horizontal sign)
    (fun j x => connectorArguments d horizontal sign x j)
    (fun j x hx => analyticAt_pi_iff.mp (connectorArguments_analytic d horizontal sign x hx.1) j)
    (fun _ => []))).1

theorem connectorArgumentGraph_branch (d : ℕ) (K : PolynomialConnectorKernel d)
    (horizontal : Bool) (sign : ℝ) (x : Space (connectorDimension d + 4))
    (hx : x ∈ connectorBase d K horizontal sign) :
    (connectorArgumentGraph d K horizontal sign).branch x = connectorArguments d horizontal sign x :=
  (Classical.choose_spec (Packages.finite_jet_graphs_proof _ _ _
    (connectorBase_open d K horizontal sign)
    (fun j x => connectorArguments d horizontal sign x j)
    (fun j x hx => analyticAt_pi_iff.mp (connectorArguments_analytic d horizontal sign x hx.1) j)
    (fun _ => []))).2 x hx

#print axioms connectorArguments_analytic
#print axioms connectorArgumentGraph

end Hilbert16.TerminalModels
