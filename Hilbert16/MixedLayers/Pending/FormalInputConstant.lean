import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastFormalRecurrenceDefs
import Hilbert16.MixedLayers.FastSeries
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private theorem fastWderiv_neg {n : ℕ} (w : (Fin n → ℕ) → ℂ)
    (f : FastSeries n) : wderiv w (-f) = -wderiv w f := by
  apply MvPowerSeries.ext
  intro d
  change w (Finsupp.equivFunOnFinite d) * MvPowerSeries.coeff d (-f) =
    MvPowerSeries.coeff d (-wderiv w f)
  simp only [map_neg, wderiv, MvPowerSeries.coeff_apply]
  change w (Finsupp.equivFunOnFinite d) * (-f d) =
    -(w (Finsupp.equivFunOnFinite d) * f d)
  ring

/-- Source: `08-mixed.tex:836–870,1084–1110`.

Split q=0 or q=k+1. Initially H is the negative constant off-balance primitive of g_1, so its state derivative vanishes and O.diagonal_inverse makes Delta H_0+g_1 equal Bal(g_1). At a successor write U for fastFormalInputPositive. O.compensated_inverse gives U_0=0; its added constant does not change the derivative. O.diagonal_inverse cancels the off-balance part of coeff0(g*U_derivative), leaving its balanced part. Unfold vwderiv coefficient0 and the exact recursive definitions.
Constants: no convergence assumption; O is an explicit hypothesis, not a call to a pending global theorem. -/
theorem fastFormalInput_constant_equation (S : MixedSpec)
    (O : FastFormalOperatorBounds S) (g : StateSeries (S.left.count + S.right.count)) (q : ℕ) :
    PowerSeries.coeff 0 (fastFormalInputSource S g q) = fastFormalInputBeta S g q := by
  cases q with
  | zero =>
      let F := PowerSeries.coeff 1 g
      have hdiag := (O.diagonal_inverse F).1
      have hderiv : PowerSeries.constantCoeff (PowerSeries.derivative g) =
          PowerSeries.coeff 1 g := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]
        simpa [PowerSeries.coeff_derivative] using PowerSeries.coeff_derivative g 0
      have hcalc : PowerSeries.coeff 0 (fastFormalInputSource S g 0) =
          -wderiv (imbW S) (fastOffPrimitive S F) + F := by
        simp [fastFormalInputSource, fastFormalInputCoefficient, fastFormalInputPositive,
          F, vwderiv, PowerSeries.coeff_mk, PowerSeries.coeff_derivative,
          fastWderiv_neg]
        rw [hderiv]
      rw [hcalc]
      change -wderiv (imbW S) (fastOffPrimitive S F) + F = fastBalancedPart S F
      rw [hdiag]
      ring_nf
  | succ q =>
      let U := fastFormalInputPositive S g q (fastFormalInputCoefficient S g q)
      let F := PowerSeries.coeff 0 (g * PowerSeries.derivative U)
      have hU0 : PowerSeries.coeff 0 U = 0 := by
        change PowerSeries.coeff 0 (stateCompensatedPrimitive
          (vwderiv (imbW S) (fastFormalInputCoefficient S g q) +
            g * PowerSeries.derivative (fastFormalInputCoefficient S g q) +
            if q = 0 then PowerSeries.derivative g else 0)) = 0
        exact (O.compensated_inverse _).1
      have hdiag := (O.diagonal_inverse F).1
      have hRec : fastFormalInputCoefficient S g (q + 1) =
          U - PowerSeries.C (fastOffPrimitive S F) := rfl
      have hcalc : PowerSeries.coeff 0 (fastFormalInputSource S g (q + 1)) =
          -wderiv (imbW S) (fastOffPrimitive S F) + F := by
        calc
          PowerSeries.coeff 0 (fastFormalInputSource S g (q + 1)) =
              PowerSeries.coeff 0
                (vwderiv (imbW S) (U - PowerSeries.C (fastOffPrimitive S F)) +
                  g * PowerSeries.derivative (U - PowerSeries.C (fastOffPrimitive S F))) := by
            simp [fastFormalInputSource, hRec]
          _ = -wderiv (imbW S) (fastOffPrimitive S F) + F := by
            simp [vwderiv, PowerSeries.coeff_mk, PowerSeries.derivative_C,
              hU0, fastWderiv_neg, F]
      rw [hcalc]
      change -wderiv (imbW S) (fastOffPrimitive S F) + F = fastBalancedPart S F
      rw [hdiag]
      ring_nf

end Hilbert16.MixedLayers
