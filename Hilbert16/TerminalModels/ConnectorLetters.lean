import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalModels.ClockIntervals
import Hilbert16.TerminalModels.ConnectorFlowIdentity
import Hilbert16.TerminalModels.ConnectorHomogeneity
import Hilbert16.TerminalModels.ConnectorKernels
import Hilbert16.TerminalModels.ConnectorNormalization
import Hilbert16.TerminalModels.ConnectorPresentation
import Hilbert16.TerminalModels.ConnectorPresentations
import Hilbert16.TerminalModels.ConnectorSystems
import Hilbert16.TerminalModels.EndpointFlows
import Hilbert16.TerminalModels.FieldCoordinates
import Hilbert16.TerminalModels.VectorTriangularGraph
/-! # Ordinary polynomial connector letters and endpoint mismatches -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set Filter
open scoped Topology

def connectorLetter (d : ℕ) (K : PolynomialConnectorKernel d) (horizontal : Bool) (sign : ℝ) :
    TerminalLetter where
  parameterCount := connectorDimension d
  argumentCount := connectorDimension d + 1
  parameter := fieldCoefficientParameter d
  presentation := connectorPresentation d K horizontal sign
  certificate := .ordinary K.ordinary
  expressionSystem := connectorExpressionSystem vector_triangular_graph_proof
    connector_squared_homogeneity_proof d K horizontal sign

@[simp] theorem connectorParameters_append (d : ℕ) (p : Space (connectorDimension d)) (e : Space 4) :
    connectorParameters d (Fin.append p e) = p := by ext i; simp [connectorParameters]

@[simp] theorem connectorEndpoints_append (d : ℕ) (p : Space (connectorDimension d)) (e : Space 4) :
    connectorEndpoints d (Fin.append p e) = e := by ext i; simp [connectorEndpoints]

@[simp] theorem fromClockCoordinates_physicalClock (horizontal : Bool) (z : Plane) :
    fromClockCoordinates horizontal (physicalClock horizontal z) (physicalClock (!horizontal) z) = z := by
  cases horizontal <;> rfl

theorem clockCoefficientArray_physical (d : ℕ) (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (horizontal : Bool) (z : Plane) :
    coefficientPolynomial d (clockCoefficientArray d (fieldCoefficientParameter d V) horizontal)
      (physicalClock horizontal z) (physicalClock (!horizontal) z) = physicalClock horizontal (V.toFun z) := by
  rw [clockCoefficientArray_eval d V hV, fromClockCoordinates_physicalClock]

theorem stateCoefficientArray_physical (d : ℕ) (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (horizontal : Bool) (z : Plane) :
    coefficientPolynomial d (stateCoefficientArray d (fieldCoefficientParameter d V) horizontal)
      (physicalClock horizontal z) (physicalClock (!horizontal) z) = physicalClock (!horizontal) (V.toFun z) := by
  rw [stateCoefficientArray_eval d V hV, fromClockCoordinates_physicalClock]

/-- The independent ordinary kernel computes the physical endpoint of every
nearby trajectory whose selected clock keeps its prescribed sign. -/
theorem connector_flow_endpoint {d : ℕ} (K : PolynomialConnectorKernel d)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (horizontal : Bool) (sign : ℝ)
    (hsign : sign ^ 2 = 1) {e₀ : Space 4} (G : EndpointFlowGerm V e₀)
    (hG : G.horizontalClock = horizontal) (e : Space 4) (he : e ∈ G.room)
    (hbase : Fin.append (fieldCoefficientParameter d V) e ∈ connectorBase d K horizontal sign)
    (hvelocity : ∀ t ∈ Icc (0 : ℝ) (G.time e),
      0 < sign * physicalClock horizontal (V.toFun (G.flow e t))) :
    physicalClock (!horizontal) (G.flow e (G.time e)) =
      physicalClock (!horizontal) (leftEndpoint e) +
        connectorRadius d horizontal sign (Fin.append (fieldCoefficientParameter d V) e) *
          K.kernel.transfer (connectorArguments d horizontal sign
            (Fin.append (fieldCoefficientParameter d V) e)) := by
  let w := Fin.append (fieldCoefficientParameter d V) e
  let r := connectorRadius d horizontal sign w
  let x : ℝ → ℝ := fun t => physicalClock horizontal (G.flow e t)
  let y : ℝ → ℝ := fun t => physicalClock (!horizontal) (G.flow e t)
  let x₀ := physicalClock horizontal (leftEndpoint e)
  let y₀ := physicalClock (!horizontal) (leftEndpoint e)
  have hrpos : 0 < r := Real.sqrt_pos.mpr hbase.1.1
  have hsignne : sign ≠ 0 := by intro h; simp [h] at hsign
  have hleftx : x 0 = x₀ := by simp [x, x₀, G.initial e he]
  have hlefty : y 0 = y₀ := by simp [y, y₀, G.initial e he]
  have hrightx : x (G.time e) = physicalClock horizontal (rightEndpoint e) := by
    simpa [x, hG] using G.hitting e he
  have hradius : sign * r ^ 2 = physicalClock horizontal (rightEndpoint e) - x₀ := by
    have hr := Real.sq_sqrt hbase.1.1.le
    change r ^ 2 = sign * connectorDelta d horizontal w at hr
    calc
      sign * r ^ 2 = sign ^ 2 * connectorDelta d horizontal w := by rw [hr]; ring
      _ = connectorDelta d horizontal w := by rw [hsign, one_mul]
      _ = _ := by simp [connectorDelta, connectorLeftClock, w, x₀]
  have hx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (G.time e)) :
      HasDerivAt x (coefficientPolynomial d
        (clockCoefficientArray d (fieldCoefficientParameter d V) horizontal) (x t) (y t)) t := by
    rw [clockCoefficientArray_physical d V hV]
    exact physicalClock_derivative horizontal (G.solution e he t ht)
  have hy (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (G.time e)) :
      HasDerivAt y (coefficientPolynomial d
        (stateCoefficientArray d (fieldCoefficientParameter d V) horizontal) (x t) (y t)) t := by
    rw [stateCoefficientArray_physical d V hV]
    exact physicalClock_derivative (!horizontal) (G.solution e he t ht)
  have hinterval := signed_clock_interval (G.time_positive e he)
    (fun t ht => physicalClock_derivative horizontal (G.solution e he t ht)) hvelocity
  have hargs : connectorArguments d horizontal sign w = Fin.snoc
      (normalizedConnectorCoefficients d
        (clockCoefficientArray d (fieldCoefficientParameter d V) horizontal)
        (stateCoefficientArray d (fieldCoefficientParameter d V) horizontal) x₀ y₀ sign r) 0 := by
    simp [connectorArguments, connectorLeftClock, connectorLeftState, w, x₀, y₀, r]
  change y (G.time e) = y₀ + r * K.kernel.transfer (connectorArguments d horizontal sign w)
  rw [hargs]
  refine connector_transfer_eq_physical K
    (clockCoefficientArray d (fieldCoefficientParameter d V) horizontal)
    (stateCoefficientArray d (fieldCoefficientParameter d V) horizontal)
    x₀ y₀ sign r hsignne hrpos.ne' ?_ ?_ x y 0 (G.time e)
    (G.time_positive e he).le hx hy ?_ ?_ hleftx hlefty ?_
  · simpa [connectorVelocity, connectorLeftClock, connectorLeftState, w, x₀, y₀] using hbase.1.2
  · rw [← hargs]
    exact hbase.2
  · intro t ht
    rw [clockCoefficientArray_physical d V hV]
    exact (mul_ne_zero_iff.mp (ne_of_gt (hvelocity t ht))).2
  · intro t ht
    have h := hinterval.2 t ht
    change (x t - x 0) / (x (G.time e) - x 0) ∈ Icc (0 : ℝ) 1 at h
    rw [hleftx, hrightx, ← hradius] at h
    exact h
  · rw [hrightx, hradius]
    ring

theorem append_endpoints_analytic {a : ℕ} (p : Space a) (e : Space 4) :
    AnalyticAt ℝ (fun y : Space 4 => Fin.append p y) e := by
  apply AnalyticAt.pi
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp only [Fin.append_left]
    exact analyticAt_const
  · intro i
    simp only [Fin.append_right]
    exact (ContinuousLinearMap.proj i : Space 4 →L[ℝ] ℝ).analyticAt e

theorem connector_tied_endpoint {d : ℕ} (K : PolynomialConnectorKernel d)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (horizontal : Bool) (sign : ℝ)
    (hsign : sign ^ 2 = 1) {e₀ : Space 4} (G : EndpointFlowGerm V e₀)
    (hG : G.horizontalClock = horizontal)
    (hbase : Fin.append (fieldCoefficientParameter d V) e₀ ∈ connectorBase d K horizontal sign)
    (hvelocity : ∀ e ∈ G.room, ∀ t ∈ Icc (0 : ℝ) (G.time e),
      0 < sign * physicalClock horizontal (V.toFun (G.flow e t))) :
    Nonempty (TiedEndpointIdentity (connectorLetter d K horizontal sign) V e₀ G) := by
  let p := fieldCoefficientParameter d V
  let U := G.room ∩ {e | Fin.append p e ∈ connectorBase d K horizontal sign}
  have hU : IsOpen U := G.room_open.inter ((connectorBase_open d K horizontal sign).preimage
    (continuous_iff_continuousAt.mpr fun e => (append_endpoints_analytic p e).continuousAt))
  let r : Space 4 → ℝ := fun e => connectorRadius d horizontal sign (Fin.append p e)
  have hr (e : Space 4) (he : e ∈ U) : 0 < r e := Real.sqrt_pos.mpr he.2.1.1
  have hran (e : Space 4) (he : e ∈ U) : AnalyticAt ℝ r e :=
    AnalyticAt.comp (g := connectorRadius d horizontal sign) (f := fun y => Fin.append p y)
      (connectorRadius_analytic d horizontal sign _ he.2.1.1) (append_endpoints_analytic p e)
  refine ⟨{
    room := U
    room_open := hU
    contains := ⟨G.contains, hbase⟩
    flow_room := inter_subset_left
    argument_room := ?_
    factor := fun e => (r e)⁻¹
    factor_analytic := fun e he => (hran e he).inv (hr e he).ne'
    factor_nonzero := fun e he => inv_ne_zero (hr e he).ne'
    identity := ?_ }⟩
  · intro e he
    change Fin.append p e ∈ (connectorArgumentGraph d K horizontal sign).base
    rw [connectorArgumentGraph_base]
    exact he.2
  · intro e he
    have hendpoint := connector_flow_endpoint K V hV horizontal sign hsign G hG e he.1 he.2
      (hvelocity e he.1)
    change connectorOutput d horizontal sign (Fin.append p e) -
      K.kernel.transfer ((connectorArgumentGraph d K horizontal sign).branch (Fin.append p e)) =
        (r e)⁻¹ * G.mismatch e
    rw [connectorArgumentGraph_branch d K horizontal sign _ he.2]
    rw [EndpointFlowGerm.mismatch, hG, hendpoint]
    simp only [connectorOutput, connectorEndpoints_append, connectorLeftState]
    change (_ - _) / r e - _ = (r e)⁻¹ * (_ - (_ + r e * _))
    field_simp [(hr e he).ne']
    ring

#print axioms connectorLetter
#print axioms connector_flow_endpoint
#print axioms connector_tied_endpoint

end Hilbert16.TerminalModels
