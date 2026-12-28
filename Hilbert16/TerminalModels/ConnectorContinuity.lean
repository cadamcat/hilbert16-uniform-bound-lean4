import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalModels.AffinePolynomials
import Hilbert16.TerminalModels.ConnectorKernels
import Hilbert16.TerminalModels.ConnectorLetters
import Hilbert16.TerminalModels.ConnectorNormalization
import Hilbert16.TerminalModels.ConnectorPresentations
import Hilbert16.TerminalModels.FieldCoordinates
/-! # Small connector coefficients at a nonsingular event -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set Filter Metric
open scoped Topology

universe u

theorem normalizedConnector_continuousAt {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (clock state : Fin (d + 1) → Fin (d + 1) → E → ℝ)
    (x y sign radius : E → ℝ) (b : E)
    (hclock : ∀ i j, ContinuousAt (clock i j) b)
    (hstate : ∀ i j, ContinuousAt (state i j) b)
    (hx : ContinuousAt x b) (hy : ContinuousAt y b)
    (hsign : ContinuousAt sign b) (hradius : ContinuousAt radius b)
    (hv : coefficientPolynomial d (fun i j => clock i j b) (x b) (y b) ≠ 0) :
    ContinuousAt (fun e => normalizedConnectorCoefficients d
      (fun i j => clock i j e) (fun i j => state i j e)
      (x e) (y e) (sign e) (radius e)) b := by
  classical
  have hvcont : ContinuousAt
      (fun e => coefficientPolynomial d (fun i j => clock i j e) (x e) (y e)) b := by
    unfold coefficientPolynomial
    fun_prop
  have ha (c : Fin (d + 1) → Fin (d + 1) → E → ℝ)
      (hc : ∀ i j, ContinuousAt (c i j) b) (i j : Fin (d + 1)) :
      ContinuousAt (fun e => affineCoefficient d (fun m n => c m n e)
        (x e) (y e) (sign e * radius e ^ 2) (radius e) i j) b := by
    unfold affineCoefficient affinePowerCoefficient
    fun_prop
  apply continuousAt_pi.mpr
  intro q
  dsimp [normalizedConnectorCoefficients]
  by_cases hside : ((Fintype.equivFin (ConnectorIndex d)).symm q).1 = 0
  · simp only [if_pos hside]
    exact ((hvcont.inv₀ hv).mul (ha clock hclock _ _)).sub continuousAt_const
  · simp only [if_neg hside]
    exact (((hsign.mul hradius).div hvcont hv).mul (ha state hstate _ _))

theorem connectorArguments_continuousAt (d : ℕ) (horizontal : Bool) (sign : ℝ)
    (x : Space (connectorDimension d + 4)) (hv : connectorVelocity d horizontal x ≠ 0) :
    ContinuousAt (connectorArguments d horizontal sign) x := by
  have hr : ContinuousAt (connectorRadius d horizontal sign) x :=
    ContinuousAt.comp (f := fun y => sign * connectorDelta d horizontal y) (g := Real.sqrt)
      Real.continuous_sqrt.continuousAt
      (continuousAt_const.mul (connectorDelta_analytic d horizontal x).continuousAt)
  have hcoeff := normalizedConnector_continuousAt
    (fun i j y => clockCoefficientArray d (connectorParameters d y) horizontal i j)
    (fun i j y => stateCoefficientArray d (connectorParameters d y) horizontal i j)
    (connectorLeftClock d horizontal) (connectorLeftState d horizontal) (fun _ => sign)
    (connectorRadius d horizontal sign) x
    (fun i j => (connectorArray_analytic d horizontal x i j).1.continuousAt)
    (fun i j => (connectorArray_analytic d horizontal x i j).2.continuousAt)
    (connectorLeftClock_analytic d horizontal x).continuousAt
    (connectorLeftState_analytic d horizontal x).continuousAt continuousAt_const hr hv
  apply continuousAt_pi.mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [connectorArguments] using (continuousAt_const (y := (0 : ℝ)) (x := x))
  · simpa [connectorArguments] using (continuousAt_pi.mp hcoeff j)

theorem append_endpoints_continuous {a : ℕ} (p : Space a) :
    Continuous (fun e : Space 4 => Fin.append p e) := by
  exact continuous_iff_continuousAt.mpr fun e => (append_endpoints_analytic p e).continuousAt

theorem connectorArguments_diagonal (d : ℕ) (V : PolynomialVectorField)
    (hV : V.DegreeLE d) (horizontal : Bool) (sign : ℝ) (z : Plane)
    (hv : physicalClock horizontal (V.toFun z) ≠ 0) :
    connectorArguments d horizontal sign (Fin.append (fieldCoefficientParameter d V) (endpointPair z z)) = 0 := by
  have hv' : coefficientPolynomial d
      (clockCoefficientArray d (fieldCoefficientParameter d V) horizontal)
      (physicalClock horizontal z) (physicalClock (!horizontal) z) ≠ 0 := by
    rwa [clockCoefficientArray_physical d V hV]
  have hleft : leftEndpoint (endpointPair z z) = z := by simp [leftEndpoint, endpointPair]
  have hright : rightEndpoint (endpointPair z z) = z := by simp [rightEndpoint, endpointPair]
  have hr : connectorRadius d horizontal sign
      (Fin.append (fieldCoefficientParameter d V) (endpointPair z z)) = 0 := by
    simp [connectorRadius, connectorDelta, connectorLeftClock, hleft, hright]
  simp only [connectorArguments, connectorParameters_append, connectorLeftClock,
    connectorLeftState, connectorEndpoints_append, hleft, hr]
  rw [normalizedConnector_zero_radius d _ _ _ _ sign hv']
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- Independent connector arguments enter the fixed coefficient box as both
proposed endpoints approach the same nonsingular event. -/
theorem exists_connector_argument_room {d : ℕ} (K : PolynomialConnectorKernel d)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane)
    (hcurve : IsSolution V curve) (t : ℝ) (horizontal : Bool) (sign : ℝ)
    (hv : physicalClock horizontal (V.toFun (curve t)) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ start finish,
      t - δ < start → start < t + δ → t - δ < finish → finish < t + δ →
      connectorArguments d horizontal sign (Fin.append (fieldCoefficientParameter d V)
        (endpointPair (curve start) (curve finish))) ∈ K.kernel.domain := by
  let p := fieldCoefficientParameter d V
  let w : ℝ × ℝ → Space (connectorDimension d + 4) :=
    fun u => Fin.append p (endpointPair (curve u.1) (curve u.2))
  have hcurvecont : Continuous curve := continuous_iff_continuousAt.mpr
    (fun s => (hcurve s).continuousAt)
  have hendpoints : Continuous (fun u : ℝ × ℝ => endpointPair (curve u.1) (curve u.2)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [endpointPair] <;> fun_prop
  have hw : Continuous w := (append_endpoints_continuous p).comp hendpoints
  have hv' : connectorVelocity d horizontal (w (t, t)) ≠ 0 := by
    have hleft : leftEndpoint (endpointPair (curve t) (curve t)) = curve t := by
      simp [leftEndpoint, endpointPair]
    change coefficientPolynomial d (clockCoefficientArray d (connectorParameters d (w (t, t))) horizontal)
      (connectorLeftClock d horizontal (w (t, t))) (connectorLeftState d horizontal (w (t, t))) ≠ 0
    dsimp only [w]
    rw [connectorParameters_append]
    simp only [connectorLeftClock, connectorLeftState, connectorEndpoints_append, hleft]
    rwa [clockCoefficientArray_physical d V hV]
  have hcont : ContinuousAt (fun u => connectorArguments d horizontal sign (w u)) (t, t) :=
    ContinuousAt.comp (g := connectorArguments d horizontal sign) (f := w)
      (connectorArguments_continuousAt d horizontal sign _ hv') hw.continuousAt
  have hzero : connectorArguments d horizontal sign (w (t, t)) = 0 :=
    connectorArguments_diagonal d V hV horizontal sign (curve t) hv
  have hmem : connectorArguments d horizontal sign (w (t, t)) ∈ K.kernel.domain := by
    rw [hzero, K.domain]
    exact mem_ball_self K.radius_positive
  obtain ⟨δ, hδ, hinside⟩ := Metric.mem_nhds_iff.mp (hcont (K.kernel.domain_open.mem_nhds hmem))
  refine ⟨δ, hδ, ?_⟩
  intro start finish hs₁ hs₂ hf₁ hf₂
  have hball : (start, finish) ∈ ball (t, t) δ := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith only [hs₁, hs₂]
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith only [hf₁, hf₂]
  have hresult := @hinside (start, finish) hball
  exact hresult

#print axioms normalizedConnector_continuousAt
#print axioms connectorArguments_continuousAt
#print axioms exists_connector_argument_room

end Hilbert16.TerminalModels
