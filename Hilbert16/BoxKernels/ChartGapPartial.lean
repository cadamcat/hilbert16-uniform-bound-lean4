import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.BoundedLogPassage
import Hilbert16.BoxKernels.ChartGapLine
import Hilbert16.BoxKernels.FactorPartial
import Hilbert16.BoxKernels.GermChartGap
import Hilbert16.BoxKernels.GermMismatch
import Hilbert16.BoxKernels.GermTransferGap
import Hilbert16.BoxKernels.MismatchHit
import Hilbert16.BoxKernels.ParameterPassage
import Hilbert16.BoxKernels.ScaledBranch
import Hilbert16.BoxKernels.TransferSlope
import Hilbert16.Challenge
import Hilbert16.TerminalModels.ConstantStateFlows
/-!
# Transverse derivative of a scale-free chart gap

At a zero of the endpoint mismatch, the proposed right endpoint is the flow
hit. Moving that endpoint along the axis transverse to the hitting clock
changes the terminal logarithm, and the scale-free transfer moves at the
chart-scalar rate. The derivative of the chart gap is the covector
`d(state) − (scalar / τ) d(clock)`. The hitting component of the vector
field makes that covector nonzero, so the analytic factor of the gap is
nonzero at the same point.
Source: 09-subdivision.tex:78–105; 10-terminal.tex:160–173,764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Logarithmic derivative of the right chart clock along the transverse line. -/
theorem hasDerivAt_right_chart_log_transverse
    (P : ScalarIdentityPiece A) (p : Space a) (x : Space 4) (horizontal : Bool)
    (hregion : Fin.append p (planeCoordinates (rightEndpoint x)) ∈ P.region) :
    HasDerivAt
      (fun s : ℝ => Real.log (endpointChartClock (P := P) p rightEndpoint
        (x + s • Pi.single (transverseRightIndex horizontal) (1 : ℝ))))
      ((fderiv ℝ (fun w : Plane =>
          (P.coordinate (Fin.append p (planeCoordinates w))).1) (rightEndpoint x)
        (Hilbert16.TerminalModels.physicalStateDirection horizontal)) /
        (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint x)))).1) 0 := by
  have hclock := hasDerivAt_right_chart_clock_transverse P p x horizontal hregion
  have hpos : (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint x)))).1 ≠ 0 :=
    (P.positive_clock _ hregion).ne'
  have h0 :
      endpointChartClock (P := P) p rightEndpoint
        (x + (0 : ℝ) • Pi.single (transverseRightIndex horizontal) (1 : ℝ)) =
      (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint x)))).1 := by
    simp [endpointChartClock]
  have hne : endpointChartClock (P := P) p rightEndpoint
      (x + (0 : ℝ) • Pi.single (transverseRightIndex horizontal) (1 : ℝ)) ≠ 0 := by
    rw [h0]
    exact hpos
  have hlog := hclock.log hne
  exact hlog.congr_deriv (by rw [h0])

/-- On the transverse right line the packed argument keeps the flow's left
endpoint and reads the moving right chart clock. -/
theorem endpointScaledArgument_right_line
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    {x : Space 4} (hx : x ∈ G.room) (horizontal : Bool) (s : ℝ) :
    endpointScaledArgument N p
        (x + s • Pi.single (transverseRightIndex horizontal) (1 : ℝ)) =
      scaledPassageArgument (n := N.factor.ordinaryCount) (r := N.profiles.count)
        (N.factor.ordinary p) (fun j => N.profiles.coefficient j p)
        (fun j => (N.profiles.clockPower j : ℝ)) (N.amplitude p)
        (Real.log (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).1)
        (Real.log (endpointChartClock (P := P) p rightEndpoint
          (x + s • Pi.single (transverseRightIndex horizontal) (1 : ℝ))))
        (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).2 := by
  have hleft := leftEndpoint_add_transverseRight horizontal x s
  have hinit := G.initial x hx
  unfold endpointScaledArgument endpointChartClock
  rw [hleft, ← hinit]

/-- At a mismatch zero, the chart gap along the transverse right line has
derivative equal to the chart covector. -/
theorem hasDerivAt_endpointChartGap_transverse
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hpow : N.clockPower = 0) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room)
    (hroom : ∀ t ∈ Icc (0 : ℝ) (G.time x),
      Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region)
    (K : ScalarKernel ((N.factor.ordinaryCount + (N.profiles.count + 2)) + 1))
    (hfield : K.field = scaledPassageKernelField (n := N.factor.ordinaryCount)
      (r := N.profiles.count) (fun j => (N.profiles.clockPower j : ℝ))
      (fun Y => N.factor.field.realValue
        (parameterFactorPoint (n := N.factor.ordinaryCount) (r := N.profiles.count)
          Y.1 Y.2.1 Y.2.2)))
    (hinput : K.input = fun q =>
      q (Fin.last (N.factor.ordinaryCount + (N.profiles.count + 2))))
    (hdom : endpointScaledArgument N p x ∈ K.domain)
    (hzero : G.mismatch x = 0) :
    HasDerivAt
      (fun s : ℝ => endpointChartGap N p K
        (x + s • Pi.single (transverseRightIndex G.horizontalClock) (1 : ℝ)))
      (fderiv ℝ (fun w : Plane =>
          (P.coordinate (Fin.append p (planeCoordinates w))).2) (rightEndpoint x)
        (Hilbert16.TerminalModels.physicalStateDirection G.horizontalClock) -
        (P.scalar p (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint x)))) /
          (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint x)))).1) *
        fderiv ℝ (fun w : Plane =>
          (P.coordinate (Fin.append p (planeCoordinates w))).1) (rightEndpoint x)
        (Hilbert16.TerminalModels.physicalStateDirection G.horizontalClock)) 0 := by
  let γ : ℝ → Space 4 := fun s =>
    x + s • Pi.single (transverseRightIndex G.horizontalClock) (1 : ℝ)
  have hhit := mismatch_zero_right_eq_hit G hx hzero
  have hright : Fin.append p (planeCoordinates (rightEndpoint x)) ∈ P.region := by
    rw [hhit]
    exact hroom (G.time x) ⟨(G.time_positive x hx).le, le_rfl⟩
  have hdomflow :
      scaledPassageArgument (n := N.factor.ordinaryCount) (r := N.profiles.count)
        (N.factor.ordinary p) (fun j => N.profiles.coefficient j p)
        (fun j => (N.profiles.clockPower j : ℝ)) (N.amplitude p)
        (Real.log (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).1)
        (Real.log (P.coordinate
          (Fin.append p (planeCoordinates (G.flow x (G.time x))))).1)
        (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).2 ∈ K.domain := by
    have hpack := endpointScaledArgument_right_line N p G hx G.horizontalClock 0
    have h0 : x + (0 : ℝ) • Pi.single (transverseRightIndex G.horizontalClock) (1 : ℝ) = x := by
      simp
    rw [h0] at hpack
    unfold endpointChartClock at hpack
    rw [hhit] at hpack
    exact hpack ▸ hdom
  let T : ℝ → ℝ := fun w =>
    K.transfer
      (scaledPassageArgument (n := N.factor.ordinaryCount) (r := N.profiles.count)
        (N.factor.ordinary p) (fun j => N.profiles.coefficient j p)
        (fun j => (N.profiles.clockPower j : ℝ)) (N.amplitude p)
        (Real.log (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).1)
        w
        (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).2)
  let wlog : ℝ → ℝ := fun s =>
    Real.log (endpointChartClock (P := P) p rightEndpoint (γ s))
  have hT : HasDerivAt T
      (P.scalar p (P.coordinate
        (Fin.append p (planeCoordinates (G.flow x (G.time x))))))
      (Real.log (P.coordinate
        (Fin.append p (planeCoordinates (G.flow x (G.time x))))).1) := by
    simpa [T] using
      hasDerivAt_terminal_log_transfer N hpow p G hp hx hroom K hfield hinput hdomflow
  have hlog : HasDerivAt wlog
      ((fderiv ℝ (fun w : Plane =>
          (P.coordinate (Fin.append p (planeCoordinates w))).1) (rightEndpoint x)
        (Hilbert16.TerminalModels.physicalStateDirection G.horizontalClock)) /
        (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint x)))).1) 0 := by
    simpa [wlog, γ] using
      hasDerivAt_right_chart_log_transverse P p x G.horizontalClock hright
  have hv : Real.log (P.coordinate
      (Fin.append p (planeCoordinates (G.flow x (G.time x))))).1 = wlog 0 := by
    simp [wlog, endpointChartClock, γ, hhit]
  have hchain := HasDerivAt.comp_of_eq 0 hT hlog hv
  have hmul :
      P.scalar p (P.coordinate
          (Fin.append p (planeCoordinates (G.flow x (G.time x))))) *
        ((fderiv ℝ (fun w : Plane =>
            (P.coordinate (Fin.append p (planeCoordinates w))).1) (rightEndpoint x)
          (Hilbert16.TerminalModels.physicalStateDirection G.horizontalClock)) /
          (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint x)))).1) =
        (P.scalar p (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint x)))) /
          (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint x)))).1) *
          fderiv ℝ (fun w : Plane =>
            (P.coordinate (Fin.append p (planeCoordinates w))).1) (rightEndpoint x)
          (Hilbert16.TerminalModels.physicalStateDirection G.horizontalClock) := by
    rw [hhit]
    simp only [mul_div_assoc, div_mul_eq_mul_div]
  have hchain' := hchain.congr_deriv hmul
  have hfun (s : ℝ) :
      K.transfer (endpointScaledArgument N p (γ s)) = T (wlog s) := by
    simpa [T, wlog, γ] using
      congrArg K.transfer
        (endpointScaledArgument_right_line N p G hx G.horizontalClock s)
  rw [Function.comp_def] at hchain'
  have htr := hchain'.congr_of_eventuallyEq (Eventually.of_forall hfun)
  have hstate : HasDerivAt
      (fun s => endpointChartState (P := P) p rightEndpoint (γ s))
      (fderiv ℝ (fun w : Plane =>
          (P.coordinate (Fin.append p (planeCoordinates w))).2) (rightEndpoint x)
        (Hilbert16.TerminalModels.physicalStateDirection G.horizontalClock)) 0 := by
    simpa [γ] using
      hasDerivAt_right_chart_state_transverse P p x G.horizontalClock hright
  have hsub := hstate.sub htr
  apply hsub.congr_of_eventuallyEq
  filter_upwards with s
  simp [endpointChartGap, γ, Pi.sub_apply]

/-- The transverse partial of the chart gap is nonzero at a mismatch zero. -/
theorem endpointChartGap_transverse_partial_ne
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hpow : N.clockPower = 0) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room)
    (hroom : ∀ t ∈ Icc (0 : ℝ) (G.time x),
      Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region)
    (K : ScalarKernel ((N.factor.ordinaryCount + (N.profiles.count + 2)) + 1))
    (hfield : K.field = scaledPassageKernelField (n := N.factor.ordinaryCount)
      (r := N.profiles.count) (fun j => (N.profiles.clockPower j : ℝ))
      (fun Y => N.factor.field.realValue
        (parameterFactorPoint (n := N.factor.ordinaryCount) (r := N.profiles.count)
          Y.1 Y.2.1 Y.2.2)))
    (hinput : K.input = fun q =>
      q (Fin.last (N.factor.ordinaryCount + (N.profiles.count + 2))))
    (hdom : endpointScaledArgument N p x ∈ K.domain)
    (hzero : G.mismatch x = 0) :
    fderiv ℝ (endpointChartGap N p K) x
      (Pi.single (transverseRightIndex G.horizontalClock) (1 : ℝ)) ≠ 0 := by
  let dir : Space 4 := Pi.single (transverseRightIndex G.horizontalClock) (1 : ℝ)
  let γ : ℝ → Space 4 := fun s => x + s • dir
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ : HasDerivAt γ dir 0 := by
    simpa [γ, dir, zero_smul, add_zero, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const dir).const_add x
  have hhit := mismatch_zero_right_eq_hit G hx hzero
  have hright : Fin.append p (planeCoordinates (rightEndpoint x)) ∈ P.region := by
    rw [hhit]
    exact hroom (G.time x) ⟨(G.time_positive x hx).le, le_rfl⟩
  have hleft : Fin.append p (planeCoordinates (leftEndpoint x)) ∈ P.region := by
    rw [← G.initial x hx]
    exact hroom 0 ⟨le_rfl, (G.time_positive x hx).le⟩
  have hclock : physicalClock G.horizontalClock
      ((A.field p).toFun (rightEndpoint x)) ≠ 0 := by
    have hraw := G.transverse_hit x hx
    have hfun : V.toFun (G.flow x (G.time x)) =
        (A.field p).toFun (G.flow x (G.time x)) :=
      congrArg (fun W : PolynomialVectorField => W.toFun (G.flow x (G.time x))) hp.symm
    rw [hfun, ← hhit] at hraw
    exact hraw
  have hmanual := hasDerivAt_endpointChartGap_transverse N hpow p G hp hx hroom K
    hfield hinput hdom hzero
  have hf : HasFDerivAt (endpointChartGap N p K)
      (fderiv ℝ (endpointChartGap N p K) x) x :=
    (endpointChartGap_analytic N p hleft hright K hdom).differentiableAt.hasFDerivAt
  have hcomp := hf.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  rw [Function.comp_def] at hcomp
  have hmanual' : HasDerivAt (fun s => endpointChartGap N p K (γ s))
      (fderiv ℝ (fun w : Plane =>
          (P.coordinate (Fin.append p (planeCoordinates w))).2) (rightEndpoint x)
        (Hilbert16.TerminalModels.physicalStateDirection G.horizontalClock) -
        (P.scalar p (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint x)))) /
          (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint x)))).1) *
        fderiv ℝ (fun w : Plane =>
          (P.coordinate (Fin.append p (planeCoordinates w))).1) (rightEndpoint x)
        (Hilbert16.TerminalModels.physicalStateDirection G.horizontalClock)) 0 := by
    simpa [γ, dir] using hmanual
  have hvalue := hcomp.unique hmanual'
  have hne := right_chart_covector_deriv_ne P p x G.horizontalClock hright hclock
  rw [← hvalue] at hne
  simpa [dir] using hne

/-- The analytic factor of the chart gap is nonzero at a mismatch zero. -/
theorem endpoint_chart_gap_factor_ne_zero
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hpow : N.clockPower = 0) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hleftFlow : ∀ e₁ ∈ G.room, ∀ e₂ ∈ G.room, leftEndpoint e₁ = leftEndpoint e₂ →
      ∀ t, G.flow e₁ t = G.flow e₂ t)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room) (hzero : G.mismatch x = 0)
    (hleft : Fin.append p (planeCoordinates (leftEndpoint x)) ∈ P.region)
    (hright : Fin.append p (planeCoordinates (rightEndpoint x)) ∈ P.region)
    (K : ScalarKernel ((N.factor.ordinaryCount + (N.profiles.count + 2)) + 1))
    (hfield : K.field = scaledPassageKernelField (n := N.factor.ordinaryCount)
      (r := N.profiles.count) (fun j => (N.profiles.clockPower j : ℝ))
      (fun Y => N.factor.field.realValue
        (parameterFactorPoint (n := N.factor.ordinaryCount) (r := N.profiles.count)
          Y.1 Y.2.1 Y.2.2)))
    (hinput : K.input = fun q =>
      q (Fin.last (N.factor.ordinaryCount + (N.profiles.count + 2))))
    (hdom : endpointScaledArgument N p x ∈ K.domain)
    (hnear : ∀ᶠ y in 𝓝 x,
      y ∈ G.room ∧
        (∀ t ∈ Icc (0 : ℝ) (G.time y),
          Fin.append p (planeCoordinates (G.flow y t)) ∈ P.region) ∧
        endpointScaledArgument N p y ∈ K.domain) :
    ∃ u : Space 4 → ℝ, AnalyticAt ℝ u x ∧
      (∀ᶠ y in 𝓝 x, endpointChartGap N p K y = G.mismatch y * u y) ∧ u x ≠ 0 := by
  obtain ⟨u, hu, heq⟩ :=
    endpoint_chart_gap_factor N hpow p G hleftFlow hp hx hzero hleft hright K
      hfield hinput hdom hnear
  have hroom : ∀ t ∈ Icc (0 : ℝ) (G.time x),
      Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region :=
    hnear.self_of_nhds.2.1
  have hpartial :=
    endpointChartGap_transverse_partial_ne N hpow p G hp hx hroom K hfield hinput hdom hzero
  have hne :=
    level_factor_ne_zero (endpointChartGap N p K) G.mismatch u x
      (transverseRightIndex G.horizontalClock)
      (endpointChartGap_analytic N p hleft hright K hdom).differentiableAt
      (germ_mismatch_analytic G hx).differentiableAt
      hu.differentiableAt hzero heq hpartial
  exact ⟨u, hu, heq, hne⟩

#print axioms hasDerivAt_right_chart_log_transverse
#print axioms endpointScaledArgument_right_line
#print axioms hasDerivAt_endpointChartGap_transverse
#print axioms endpointChartGap_transverse_partial_ne
#print axioms endpoint_chart_gap_factor_ne_zero

end Hilbert16.BoxKernels
