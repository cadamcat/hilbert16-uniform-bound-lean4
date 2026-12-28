import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.ChartGapFactorRoom
import Hilbert16.BoxKernels.ChartGapLine
import Hilbert16.BoxKernels.ChartGapPartial
import Hilbert16.BoxKernels.FactorPartial
import Hilbert16.BoxKernels.GermChartGap
import Hilbert16.BoxKernels.GermMismatch
import Hilbert16.BoxKernels.LogPassage
import Hilbert16.BoxKernels.LogSegment
import Hilbert16.BoxKernels.MismatchHit
import Hilbert16.BoxKernels.PowerChartGap
import Hilbert16.BoxKernels.PowerTransferGap
import Hilbert16.BoxKernels.PowerTransferSlope
import Hilbert16.Challenge
import Hilbert16.TerminalModels.ConstantStateFlows
/-!
# Transverse derivative of a clock-power chart gap

At a zero of the endpoint mismatch, the proposed right endpoint is the flow
hit. Moving that endpoint along the axis transverse to the hitting clock
changes the terminal logarithm, and the clock-power transfer moves at the
chart-scalar rate. The derivative of the chart gap is the covector
`d(state) - (scalar / τ) d(clock)`. The hitting component of the vector
field makes that covector nonzero, so the analytic factor of the gap is
nonzero on an open neighborhood of the same point.
Source: 09-subdivision.tex:78–105; 10-terminal.tex:160–195,764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- On the transverse right line the packed argument keeps the flow's left
endpoint and reads the moving right chart clock. -/
theorem endpointPowerArgument_right_line
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    {x : Space 4} (hx : x ∈ G.room) (horizontal : Bool) (s : ℝ) :
    endpointPowerArgument N p
        (x + s • Pi.single (transverseRightIndex horizontal) (1 : ℝ)) =
      powerFinishArgument (fun j => N.profiles.coefficient j p) (N.amplitude p)
        (Real.log (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).1)
        (Real.log (endpointChartClock (P := P) p rightEndpoint
          (x + s • Pi.single (transverseRightIndex horizontal) (1 : ℝ))))
        (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).2 := by
  have hleft := leftEndpoint_add_transverseRight horizontal x s
  have hinit := G.initial x hx
  unfold endpointPowerArgument powerFinishArgument endpointChartClock endpointChartState
  rw [hleft, ← hinit]

/-- At a mismatch zero, the clock-power chart gap along the transverse right
line has derivative equal to the chart covector. -/
theorem hasDerivAt_endpointPowerGap_transverse
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room)
    (hroom : ∀ t ∈ Icc (0 : ℝ) (G.time x),
      Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region)
    (K : ScalarKernel (N.profiles.count + 4))
    (hfield : K.field =
      fun y =>
        passageSlope (Fin.init y.1) *
          (passageFinish (Fin.init y.1) - passageStart (Fin.init y.1)) *
          Real.rpow (Real.exp (logSegment
            (passageStart (Fin.init y.1))
            (passageFinish (Fin.init y.1))
            y.2.1)) (N.clockPower : ℝ) *
          N.factor.value p
            (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
              (passageCoeff (Fin.init y.1))
              (passageStart (Fin.init y.1))
              (passageFinish (Fin.init y.1))
              y.2.1)
            y.2.2)
    (hinput : K.input = fun q => q (Fin.last (N.profiles.count + 3)))
    (hdom : endpointPowerArgument N p x ∈ K.domain)
    (hzero : G.mismatch x = 0) :
    HasDerivAt
      (fun s : ℝ => endpointPowerGap N p K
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
      powerFinishArgument (fun j => N.profiles.coefficient j p) (N.amplitude p)
        (Real.log (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).1)
        (Real.log (P.coordinate
          (Fin.append p (planeCoordinates (G.flow x (G.time x))))).1)
        (P.coordinate (Fin.append p (planeCoordinates (G.flow x 0)))).2 ∈ K.domain := by
    have hpack := endpointPowerArgument_right_line N p G hx G.horizontalClock 0
    have h0 : x + (0 : ℝ) • Pi.single (transverseRightIndex G.horizontalClock) (1 : ℝ) = x := by
      simp
    rw [h0] at hpack
    unfold endpointChartClock at hpack
    rw [hhit] at hpack
    exact hpack ▸ hdom
  let T : ℝ → ℝ := fun w =>
    K.transfer
      (powerFinishArgument (fun j => N.profiles.coefficient j p) (N.amplitude p)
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
      hasDerivAt_power_terminal_log_transfer N p G hp hx hroom K hfield hinput hdomflow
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
      K.transfer (endpointPowerArgument N p (γ s)) = T (wlog s) := by
    simpa [T, wlog, γ] using
      congrArg K.transfer
        (endpointPowerArgument_right_line N p G hx G.horizontalClock s)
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
  simp [endpointPowerGap, γ, Pi.sub_apply]

/-- The transverse partial of the clock-power chart gap is nonzero at a
mismatch zero. -/
theorem endpointPowerGap_transverse_partial_ne
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room)
    (hroom : ∀ t ∈ Icc (0 : ℝ) (G.time x),
      Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region)
    (K : ScalarKernel (N.profiles.count + 4))
    (hfield : K.field =
      fun y =>
        passageSlope (Fin.init y.1) *
          (passageFinish (Fin.init y.1) - passageStart (Fin.init y.1)) *
          Real.rpow (Real.exp (logSegment
            (passageStart (Fin.init y.1))
            (passageFinish (Fin.init y.1))
            y.2.1)) (N.clockPower : ℝ) *
          N.factor.value p
            (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
              (passageCoeff (Fin.init y.1))
              (passageStart (Fin.init y.1))
              (passageFinish (Fin.init y.1))
              y.2.1)
            y.2.2)
    (hinput : K.input = fun q => q (Fin.last (N.profiles.count + 3)))
    (hdom : endpointPowerArgument N p x ∈ K.domain)
    (hzero : G.mismatch x = 0) :
    fderiv ℝ (endpointPowerGap N p K) x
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
  have hmanual := hasDerivAt_endpointPowerGap_transverse N p G hp hx hroom K
    hfield hinput hdom hzero
  have hf : HasFDerivAt (endpointPowerGap N p K)
      (fderiv ℝ (endpointPowerGap N p K) x) x :=
    (endpointPowerGap_analytic N p hleft hright K hdom).differentiableAt.hasFDerivAt
  have hcomp := hf.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  rw [Function.comp_def] at hcomp
  have hmanual' : HasDerivAt (fun s => endpointPowerGap N p K (γ s))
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

/-- The analytic factor of the clock-power chart gap is nonzero at a mismatch
zero. -/
theorem endpoint_power_gap_factor_ne_zero
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hleftFlow : ∀ e₁ ∈ G.room, ∀ e₂ ∈ G.room, leftEndpoint e₁ = leftEndpoint e₂ →
      ∀ t, G.flow e₁ t = G.flow e₂ t)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room) (hzero : G.mismatch x = 0)
    (hleft : Fin.append p (planeCoordinates (leftEndpoint x)) ∈ P.region)
    (hright : Fin.append p (planeCoordinates (rightEndpoint x)) ∈ P.region)
    (K : ScalarKernel (N.profiles.count + 4))
    (hfield : K.field =
      fun y =>
        passageSlope (Fin.init y.1) *
          (passageFinish (Fin.init y.1) - passageStart (Fin.init y.1)) *
          Real.rpow (Real.exp (logSegment
            (passageStart (Fin.init y.1))
            (passageFinish (Fin.init y.1))
            y.2.1)) (N.clockPower : ℝ) *
          N.factor.value p
            (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
              (passageCoeff (Fin.init y.1))
              (passageStart (Fin.init y.1))
              (passageFinish (Fin.init y.1))
              y.2.1)
            y.2.2)
    (hinput : K.input = fun q => q (Fin.last (N.profiles.count + 3)))
    (hdom : endpointPowerArgument N p x ∈ K.domain)
    (hnear : ∀ᶠ y in 𝓝 x,
      y ∈ G.room ∧
        (∀ t ∈ Icc (0 : ℝ) (G.time y),
          Fin.append p (planeCoordinates (G.flow y t)) ∈ P.region) ∧
        endpointPowerArgument N p y ∈ K.domain) :
    ∃ u : Space 4 → ℝ, AnalyticAt ℝ u x ∧
      (∀ᶠ y in 𝓝 x, endpointPowerGap N p K y = G.mismatch y * u y) ∧ u x ≠ 0 := by
  obtain ⟨u, hu, heq⟩ :=
    endpoint_power_gap_factor N p G hleftFlow hp hx hzero hleft hright K
      hfield hinput hdom hnear
  have hroom : ∀ t ∈ Icc (0 : ℝ) (G.time x),
      Fin.append p (planeCoordinates (G.flow x t)) ∈ P.region :=
    hnear.self_of_nhds.2.1
  have hpartial :=
    endpointPowerGap_transverse_partial_ne N p G hp hx hroom K hfield hinput hdom hzero
  have hne :=
    level_factor_ne_zero (endpointPowerGap N p K) G.mismatch u x
      (transverseRightIndex G.horizontalClock)
      (endpointPowerGap_analytic N p hleft hright K hdom).differentiableAt
      (germ_mismatch_analytic G hx).differentiableAt
      hu.differentiableAt hzero heq hpartial
  exact ⟨u, hu, heq, hne⟩

/-- An open neighborhood of a mismatch zero carries a nonvanishing analytic
factor of the clock-power chart gap. -/
theorem endpoint_power_gap_factor_room
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    {V : PolynomialVectorField} {e : Space 4} (G : EndpointFlowGerm V e)
    (hleftFlow : ∀ e₁ ∈ G.room, ∀ e₂ ∈ G.room, leftEndpoint e₁ = leftEndpoint e₂ →
      ∀ t, G.flow e₁ t = G.flow e₂ t)
    (hp : A.field p = V) {x : Space 4} (hx : x ∈ G.room) (hzero : G.mismatch x = 0)
    (hleft : Fin.append p (planeCoordinates (leftEndpoint x)) ∈ P.region)
    (hright : Fin.append p (planeCoordinates (rightEndpoint x)) ∈ P.region)
    (K : ScalarKernel (N.profiles.count + 4))
    (hfield : K.field =
      fun y =>
        passageSlope (Fin.init y.1) *
          (passageFinish (Fin.init y.1) - passageStart (Fin.init y.1)) *
          Real.rpow (Real.exp (logSegment
            (passageStart (Fin.init y.1))
            (passageFinish (Fin.init y.1))
            y.2.1)) (N.clockPower : ℝ) *
          N.factor.value p
            (logSegmentProfile (fun j => (N.profiles.clockPower j : ℝ))
              (passageCoeff (Fin.init y.1))
              (passageStart (Fin.init y.1))
              (passageFinish (Fin.init y.1))
              y.2.1)
            y.2.2)
    (hinput : K.input = fun q => q (Fin.last (N.profiles.count + 3)))
    (hdom : endpointPowerArgument N p x ∈ K.domain)
    (hnear : ∀ᶠ y in 𝓝 x,
      y ∈ G.room ∧
        (∀ t ∈ Icc (0 : ℝ) (G.time y),
          Fin.append p (planeCoordinates (G.flow y t)) ∈ P.region) ∧
        endpointPowerArgument N p y ∈ K.domain) :
    ∃ room : Set (Space 4), IsOpen room ∧ x ∈ room ∧
      (∀ y ∈ room, y ∈ G.room ∧
        (∀ t ∈ Icc (0 : ℝ) (G.time y),
          Fin.append p (planeCoordinates (G.flow y t)) ∈ P.region) ∧
        endpointPowerArgument N p y ∈ K.domain) ∧
      ∃ u : Space 4 → ℝ, AnalyticOnNhd ℝ u room ∧
        (∀ y ∈ room, endpointPowerGap N p K y = G.mismatch y * u y) ∧
        (∀ y ∈ room, u y ≠ 0) := by
  obtain ⟨u, hu, hid, hne⟩ :=
    endpoint_power_gap_factor_ne_zero N p G hleftFlow hp hx hzero hleft hright K
      hfield hinput hdom hnear
  obtain ⟨r, hr, hball⟩ := hu.exists_ball_analyticOnNhd
  obtain ⟨t, ht, hto, hxt⟩ := mem_nhds_iff.mp hid
  obtain ⟨s, hs, hso, hxs⟩ := mem_nhds_iff.mp (hu.continuousAt.eventually_ne hne)
  obtain ⟨nset, hn, hno, hxn⟩ := mem_nhds_iff.mp hnear
  let room : Set (Space 4) := Metric.ball x r ∩ t ∩ s ∩ nset
  have hopen : IsOpen room :=
    ((Metric.isOpen_ball.inter hto).inter hso).inter hno
  have hxroom : x ∈ room :=
    ⟨⟨⟨Metric.mem_ball_self hr, hxt⟩, hxs⟩, hxn⟩
  refine ⟨room, hopen, hxroom, ?_, u, ?_, ?_, ?_⟩
  · intro y hy
    exact hn hy.2
  · intro y hy
    exact hball y hy.1.1.1
  · intro y hy
    exact ht hy.1.1.2
  · intro y hy
    exact hs hy.1.2

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.endpointPowerArgument_right_line
#print axioms Hilbert16.BoxKernels.hasDerivAt_endpointPowerGap_transverse
#print axioms Hilbert16.BoxKernels.endpointPowerGap_transverse_partial_ne
#print axioms Hilbert16.BoxKernels.endpoint_power_gap_factor_ne_zero
#print axioms Hilbert16.BoxKernels.endpoint_power_gap_factor_room
