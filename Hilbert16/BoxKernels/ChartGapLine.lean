import Mathlib.Analysis.Calculus.Deriv.Prod
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.ChartGapDirection
import Hilbert16.BoxKernels.GermChartGap
import Hilbert16.BoxKernels.GermMismatch
import Hilbert16.Challenge
import Hilbert16.TerminalModels.ConstantStateFlows
/-!
# Transverse endpoint line of a scalar chart

Moving the proposed right endpoint along the physical axis transverse to
the hitting clock moves that endpoint at unit speed in
`physicalStateDirection`. The chart clock and chart state therefore have
directional derivatives given by the chart differential. Their covector
`d(state) − (scalar / τ) d(clock)` has nonzero derivative along the line.
Source: 09-subdivision.tex:78–105; 10-terminal.tex:764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Filter
open scoped Topology

/-- The proposed right endpoint moves at unit speed in the physical direction
transverse to the hitting clock. -/
theorem hasDerivAt_rightEndpoint_transverse (horizontal : Bool) (x : Space 4) :
    HasDerivAt
      (fun s : ℝ =>
        rightEndpoint (x + s • Pi.single (transverseRightIndex horizontal) (1 : ℝ)))
      (Hilbert16.TerminalModels.physicalStateDirection horizontal) 0 := by
  cases horizontal
  · have hfun :
        (fun s : ℝ =>
          rightEndpoint (x + s • Pi.single (transverseRightIndex false) (1 : ℝ))) =
          fun s => (x 2 + s, x 3) := by
      funext s
      simp [rightEndpoint, transverseRightIndex, Pi.add_apply, Pi.smul_apply,
        Pi.single_eq_same, Pi.single_eq_of_ne]
    rw [hfun]
    simpa [Hilbert16.TerminalModels.physicalStateDirection] using
      ((hasDerivAt_id (0 : ℝ)).const_add (x 2)).prodMk (hasDerivAt_const (0 : ℝ) (x 3))
  · have hfun :
        (fun s : ℝ =>
          rightEndpoint (x + s • Pi.single (transverseRightIndex true) (1 : ℝ))) =
          fun s => (x 2, x 3 + s) := by
      funext s
      simp [rightEndpoint, transverseRightIndex, Pi.add_apply, Pi.smul_apply,
        Pi.single_eq_same, Pi.single_eq_of_ne]
    rw [hfun]
    simpa [Hilbert16.TerminalModels.physicalStateDirection] using
      ((hasDerivAt_const (0 : ℝ) (x 2)).prodMk ((hasDerivAt_id (0 : ℝ)).const_add (x 3)))

/-- Directional derivative of the chart clock along the transverse right line. -/
theorem hasDerivAt_right_chart_clock_transverse
    {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (p : Space a) (x : Space 4) (horizontal : Bool)
    (hregion : Fin.append p (planeCoordinates (rightEndpoint x)) ∈ P.region) :
    HasDerivAt
      (fun s : ℝ => endpointChartClock (P := P) p rightEndpoint
        (x + s • Pi.single (transverseRightIndex horizontal) (1 : ℝ)))
      (fderiv ℝ (fun w : Plane =>
          (P.coordinate (Fin.append p (planeCoordinates w))).1) (rightEndpoint x)
        (Hilbert16.TerminalModels.physicalStateDirection horizontal)) 0 := by
  have hline := hasDerivAt_rightEndpoint_transverse horizontal x
  have houter : HasFDerivAt
      (fun w : Plane => (P.coordinate (Fin.append p (planeCoordinates w))).1)
      (fderiv ℝ (fun w : Plane =>
          (P.coordinate (Fin.append p (planeCoordinates w))).1) (rightEndpoint x))
      (rightEndpoint x) :=
    (analyticAt_fst.comp
      (P.coordinate_analytic p (rightEndpoint x) hregion)).differentiableAt.hasFDerivAt
  have hpt : rightEndpoint x =
      rightEndpoint (x + (0 : ℝ) • Pi.single (transverseRightIndex horizontal) (1 : ℝ)) := by
    simp
  simpa [endpointChartClock, Function.comp_def] using
    houter.comp_hasDerivAt_of_eq 0 hline hpt

/-- Directional derivative of the chart state along the transverse right line. -/
theorem hasDerivAt_right_chart_state_transverse
    {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (p : Space a) (x : Space 4) (horizontal : Bool)
    (hregion : Fin.append p (planeCoordinates (rightEndpoint x)) ∈ P.region) :
    HasDerivAt
      (fun s : ℝ => endpointChartState (P := P) p rightEndpoint
        (x + s • Pi.single (transverseRightIndex horizontal) (1 : ℝ)))
      (fderiv ℝ (fun w : Plane =>
          (P.coordinate (Fin.append p (planeCoordinates w))).2) (rightEndpoint x)
        (Hilbert16.TerminalModels.physicalStateDirection horizontal)) 0 := by
  have hline := hasDerivAt_rightEndpoint_transverse horizontal x
  have houter : HasFDerivAt
      (fun w : Plane => (P.coordinate (Fin.append p (planeCoordinates w))).2)
      (fderiv ℝ (fun w : Plane =>
          (P.coordinate (Fin.append p (planeCoordinates w))).2) (rightEndpoint x))
      (rightEndpoint x) :=
    (analyticAt_snd.comp
      (P.coordinate_analytic p (rightEndpoint x) hregion)).differentiableAt.hasFDerivAt
  have hpt : rightEndpoint x =
      rightEndpoint (x + (0 : ℝ) • Pi.single (transverseRightIndex horizontal) (1 : ℝ)) := by
    simp
  simpa [endpointChartState, Function.comp_def] using
    houter.comp_hasDerivAt_of_eq 0 hline hpt

/-- Along the transverse right line, `state − (scalar / τ) clock` has derivative
equal to the chart covector. -/
theorem hasDerivAt_right_chart_covector
    {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (p : Space a) (x : Space 4) (horizontal : Bool)
    (hregion : Fin.append p (planeCoordinates (rightEndpoint x)) ∈ P.region) :
    HasDerivAt
      (fun s : ℝ =>
        endpointChartState (P := P) p rightEndpoint
          (x + s • Pi.single (transverseRightIndex horizontal) (1 : ℝ)) -
        (P.scalar p (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint x)))) /
          (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint x)))).1) *
        endpointChartClock (P := P) p rightEndpoint
          (x + s • Pi.single (transverseRightIndex horizontal) (1 : ℝ)))
      (fderiv ℝ (fun w : Plane =>
          (P.coordinate (Fin.append p (planeCoordinates w))).2) (rightEndpoint x)
        (Hilbert16.TerminalModels.physicalStateDirection horizontal) -
        (P.scalar p (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint x)))) /
          (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint x)))).1) *
        fderiv ℝ (fun w : Plane =>
          (P.coordinate (Fin.append p (planeCoordinates w))).1) (rightEndpoint x)
        (Hilbert16.TerminalModels.physicalStateDirection horizontal)) 0 := by
  let α : ℝ :=
    P.scalar p (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint x)))) /
      (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint x)))).1
  have hstate := hasDerivAt_right_chart_state_transverse P p x horizontal hregion
  have hclockd := hasDerivAt_right_chart_clock_transverse P p x horizontal hregion
  have hsub := hstate.sub (hclockd.const_mul α)
  apply hsub.congr_of_eventuallyEq
  filter_upwards with s
  simp [α, Pi.sub_apply]

theorem right_chart_covector_deriv_ne
    {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (p : Space a) (x : Space 4) (horizontal : Bool)
    (hregion : Fin.append p (planeCoordinates (rightEndpoint x)) ∈ P.region)
    (hclock : physicalClock horizontal ((A.field p).toFun (rightEndpoint x)) ≠ 0) :
    fderiv ℝ (fun w : Plane =>
        (P.coordinate (Fin.append p (planeCoordinates w))).2) (rightEndpoint x)
      (Hilbert16.TerminalModels.physicalStateDirection horizontal) -
      (P.scalar p (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint x)))) /
        (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint x)))).1) *
      fderiv ℝ (fun w : Plane =>
        (P.coordinate (Fin.append p (planeCoordinates w))).1) (rightEndpoint x)
      (Hilbert16.TerminalModels.physicalStateDirection horizontal) ≠ 0 :=
  chart_scalar_transverse_gap_ne P p (rightEndpoint x) hregion horizontal hclock

#print axioms hasDerivAt_rightEndpoint_transverse
#print axioms hasDerivAt_right_chart_clock_transverse
#print axioms hasDerivAt_right_chart_state_transverse
#print axioms hasDerivAt_right_chart_covector
#print axioms right_chart_covector_deriv_ne

end Hilbert16.BoxKernels
