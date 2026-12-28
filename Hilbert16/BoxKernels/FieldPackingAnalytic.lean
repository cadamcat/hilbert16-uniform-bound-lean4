import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.GermChartGap
import Hilbert16.BoxKernels.GermTransferGap
import Hilbert16.BoxKernels.ScaledArgumentAnalytic
import Hilbert16.BoxKernels.ScaledBranch
/-!
# Joint analyticity of a reencoded scale-free packing

Ordinary factor data, profile coefficients, and the amplitude may vary with
one parameter. Once those maps and the endpoint logarithms are analytic, the
packed scale-free argument is analytic in the same variable. A positive
analytic clock contributes its logarithm.
Source: 10-terminal.tex:160–173,190–195.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint

variable {n r : ℕ}

/-- The logarithm of an analytic positive clock is analytic. -/
theorem positive_clock_log_analytic {k : ℕ} (clock : Space k → ℝ) {θ : Space k}
    (hclock : AnalyticAt ℝ clock θ) (hpos : 0 < clock θ) :
    AnalyticAt ℝ (fun y => Real.log (clock y)) θ := by
  have hraw := (analyticAt_log hpos).comp hclock
  rw [Function.comp_def] at hraw
  exact hraw

/-- Two positive clocks and one chart state pack as analytic logarithmic data. -/
theorem endpoint_logData_of_clocks_analytic {k : ℕ}
    (clockL clockR stateL : Space k → ℝ) {θ : Space k}
    (hL : AnalyticAt ℝ clockL θ) (hR : AnalyticAt ℝ clockR θ)
    (hS : AnalyticAt ℝ stateL θ) (hposL : 0 < clockL θ) (hposR : 0 < clockR θ) :
    AnalyticAt ℝ (fun y => (Real.log (clockL y), Real.log (clockR y), stateL y)) θ :=
  (positive_clock_log_analytic clockL hL hposL).prod
    ((positive_clock_log_analytic clockR hR hposR).prod hS)

/-- The scale-free packing is analytic when the ordinary block, the profile
coefficients, the amplitude, and the logarithmic endpoint data all vary
analytically. -/
theorem scaledPassageArgument_parameter_analytic
    {k : ℕ} (ordinary : Space k → Space n) (coeff : Space k → Space r)
    (exponent : Fin r → ℝ) (amplitude : Space k → ℝ)
    (logData : Space k → ℝ × ℝ × ℝ) {θ : Space k}
    (hordinary : AnalyticAt ℝ ordinary θ) (hcoeff : AnalyticAt ℝ coeff θ)
    (hamplitude : AnalyticAt ℝ amplitude θ) (hlog : AnalyticAt ℝ logData θ) :
    AnalyticAt ℝ (fun y =>
      scaledPassageArgument (ordinary y) (coeff y) exponent (amplitude y)
        (logData y).1 (logData y).2.1 (logData y).2.2) θ := by
  have hu : AnalyticAt ℝ (fun y => (logData y).1) θ := analyticAt_fst.comp hlog
  have hv : AnalyticAt ℝ (fun y => (logData y).2.1) θ :=
    analyticAt_fst.comp (analyticAt_snd.comp hlog)
  have hz : AnalyticAt ℝ (fun y => (logData y).2.2) θ :=
    analyticAt_snd.comp (analyticAt_snd.comp hlog)
  have hL : AnalyticAt ℝ (fun y => (logData y).2.1 - (logData y).1) θ := hv.sub hu
  have hb : AnalyticAt ℝ
      (fun y => amplitude y * ((logData y).2.1 - (logData y).1)) θ :=
    hamplitude.mul hL
  have hC : AnalyticAt ℝ
      (fun y => fun j => coeff y j * Real.exp (exponent j * (logData y).1)) θ := by
    apply AnalyticAt.pi
    intro j
    have hcoord : AnalyticAt ℝ (fun y => coeff y j) θ :=
      ((ContinuousLinearMap.proj j : Space r →L[ℝ] ℝ).analyticAt (coeff θ)).comp hcoeff
    exact hcoord.mul ((analyticAt_const.mul hu).rexp')
  have hCL : AnalyticAt ℝ
      (fun y =>
        (Fin.snoc (fun j => coeff y j * Real.exp (exponent j * (logData y).1))
          ((logData y).2.1 - (logData y).1) : Space (r + 1))) θ := by
    have hraw := (snocSpace_analytic (m := r)
      ((fun j => coeff θ j * Real.exp (exponent j * (logData θ).1)),
        (logData θ).2.1 - (logData θ).1)).comp_of_eq (hC.prod hL) rfl
    rw [Function.comp_def] at hraw
    exact hraw
  have htail : AnalyticAt ℝ
      (fun y =>
        (Fin.snoc
          (Fin.snoc (fun j => coeff y j * Real.exp (exponent j * (logData y).1))
            ((logData y).2.1 - (logData y).1) : Space (r + 1))
          (amplitude y * ((logData y).2.1 - (logData y).1)) : Space (r + 2))) θ := by
    have hraw := (snocSpace_analytic (m := r + 1)
      ((Fin.snoc (fun j => coeff θ j * Real.exp (exponent j * (logData θ).1))
          ((logData θ).2.1 - (logData θ).1) : Space (r + 1)),
        amplitude θ * ((logData θ).2.1 - (logData θ).1))).comp_of_eq
        (hCL.prod hb) rfl
    rw [Function.comp_def] at hraw
    exact hraw
  have happ : AnalyticAt ℝ
      (fun y =>
        Fin.append (ordinary y)
          (Fin.snoc
            (Fin.snoc (fun j => coeff y j * Real.exp (exponent j * (logData y).1))
              ((logData y).2.1 - (logData y).1) : Space (r + 1))
            (amplitude y * ((logData y).2.1 - (logData y).1)) : Space (r + 2))) θ := by
    have hraw := (appendSpace_analytic (m := n) (k := r + 2)
      (ordinary θ,
        (Fin.snoc
          (Fin.snoc (fun j => coeff θ j * Real.exp (exponent j * (logData θ).1))
            ((logData θ).2.1 - (logData θ).1) : Space (r + 1))
          (amplitude θ * ((logData θ).2.1 - (logData θ).1)) : Space (r + 2)))).comp_of_eq
        (hordinary.prod htail) rfl
    rw [Function.comp_def] at hraw
    exact hraw
  have hraw := (snocSpace_analytic (m := n + (r + 2))
    (Fin.append (ordinary θ)
      (Fin.snoc
        (Fin.snoc (fun j => coeff θ j * Real.exp (exponent j * (logData θ).1))
          ((logData θ).2.1 - (logData θ).1) : Space (r + 1))
        (amplitude θ * ((logData θ).2.1 - (logData θ).1)) : Space (r + 2)),
      (logData θ).2.2)).comp_of_eq (happ.prod hz) rfl
  rw [Function.comp_def] at hraw
  simpa [scaledPassageArgument] using hraw

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Reencoded field data and endpoint clocks reproduce the scale-free argument
of the original chart. -/
theorem parameter_packing_eq_endpoint
    {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε) {k : ℕ}
    (ordinary : Space k → Space N.factor.ordinaryCount)
    (coeff : Space k → Space N.profiles.count) (amplitude : Space k → ℝ)
    (clockL clockR stateL : Space k → ℝ) (θ : Space k) (p : Space a) (e : Space 4)
    (hordinary : ordinary θ = N.factor.ordinary p)
    (hcoeff : coeff θ = fun j => N.profiles.coefficient j p)
    (hamplitude : amplitude θ = N.amplitude p)
    (hclockL : clockL θ =
      (P.coordinate (Fin.append p (planeCoordinates (leftEndpoint e)))).1)
    (hclockR : clockR θ =
      (P.coordinate (Fin.append p (planeCoordinates (rightEndpoint e)))).1)
    (hstateL : stateL θ =
      (P.coordinate (Fin.append p (planeCoordinates (leftEndpoint e)))).2) :
    scaledPassageArgument (ordinary θ) (coeff θ)
        (fun j => (N.profiles.clockPower j : ℝ)) (amplitude θ)
        (Real.log (clockL θ)) (Real.log (clockR θ)) (stateL θ) =
      endpointScaledArgument N p e := by
  unfold endpointScaledArgument
  rw [hordinary, hcoeff, hamplitude, hclockL, hclockR, hstateL]

#print axioms positive_clock_log_analytic
#print axioms endpoint_logData_of_clocks_analytic
#print axioms scaledPassageArgument_parameter_analytic
#print axioms parameter_packing_eq_endpoint

end Hilbert16.BoxKernels
