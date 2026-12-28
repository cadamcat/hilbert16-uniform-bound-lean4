import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastFormalRecurrenceDefs
import Hilbert16.MixedLayers.FastSeries
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Source: `08-mixed.tex:836–870,1084–1110`.

Unfold the successor as U minus a state-constant series. The derivative of that correction is0. U is stateCompensatedPrimitive applied to the displayed source, so O.compensated_inverse identifies X*U_derivative with source minus its state coefficient0. Rewrite that coefficient by hconstant q.
Constants: exact multiplied input equation at order q+1; explicit preceding constant-row identity. -/
theorem fastFormalInput_successor_equation (S : MixedSpec)
    (O : FastFormalOperatorBounds S) (g : StateSeries (S.left.count + S.right.count))
    (hconstant : ∀ q : ℕ, PowerSeries.coeff 0 (fastFormalInputSource S g q) =
      fastFormalInputBeta S g q) (q : ℕ) :
    PowerSeries.X * PowerSeries.derivative (fastFormalInputCoefficient S g (q + 1)) =
      fastFormalInputSource S g q - PowerSeries.C (fastFormalInputBeta S g q) := by
  let U := fastFormalInputPositive S g q (fastFormalInputCoefficient S g q)
  have hrec : fastFormalInputCoefficient S g (q + 1) =
      U - PowerSeries.C (fastOffPrimitive S
        (PowerSeries.coeff 0 (g * PowerSeries.derivative U))) := rfl
  have hU : PowerSeries.X * PowerSeries.derivative U =
      fastFormalInputSource S g q -
        PowerSeries.C (PowerSeries.coeff 0 (fastFormalInputSource S g q)) := by
    simpa [U, fastFormalInputPositive, fastFormalInputSource] using
      (O.compensated_inverse (fastFormalInputSource S g q)).2
  calc
    PowerSeries.X * PowerSeries.derivative (fastFormalInputCoefficient S g (q + 1)) =
        PowerSeries.X * PowerSeries.derivative U := by
          rw [hrec]
          simp
    _ = fastFormalInputSource S g q - PowerSeries.C (fastFormalInputBeta S g q) := by
      rw [hU, hconstant q]

end Hilbert16.MixedLayers
