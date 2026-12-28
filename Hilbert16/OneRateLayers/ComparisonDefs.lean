import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Normalization residual and approximate solution along the layer polygon

The reduced transform and the full truncated drift are evaluated at general
fast arguments. The normalization residual is the defect of the conjugacy
equation `W(s, E, u + t) = C + h ∂ₛ t + ∂ᵤ t · C + Δ t`, where `Δ` is the
derivative along the layer flow of the fast arguments. Along the polygon the
approximate solution is the transformed solution of the reduced drift in
complex slow time.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The fast arguments transported by the layer flow for fast time `τ`: left
layers decay with their weights and right layers grow with theirs. -/
def layerFlowFast (S : LayerSpec) (τ : ℂ) (E : ComplexSpace (layerFastDimension S)) :
    ComplexSpace (layerFastDimension S) :=
  Fin.append (fun i => E (Fin.castAdd S.right.count i) * Complex.exp (-(S.left.weight i : ℂ) * τ))
    (fun i => E (Fin.natAdd S.left.count i) * Complex.exp ((S.right.weight i : ℂ) * τ))

/-- The canonical balanced drift modulo the charge ideal, truncated at slow
order `J`, at general fast arguments. -/
def chargeFullDrift {S : LayerSpec} {R : LayerRectification S} (N : LayerFormalNormalization R)
    (K J : ℕ) (x : OneRatePoint S.ordinaryDimension) (E : ComplexSpace (layerFastDimension S))
    (h : ℂ) : ℂ :=
  ∑ j ∈ Finset.range J, h ^ j * ∑' μ : LayerFastIndex S,
    if chargeRetained S K μ ∧ 1 ≤ layerLeftCharge S μ then
      N.drift j μ x * fastMonomial E μ
    else 0

/-- The residual of the reduced, truncated normalization in the conjugacy
equation of the rectified field: field at the transformed state minus drift,
weighted slow derivative, state derivative times drift and the layer-flow
derivative of the transform. -/
def layerNormalResidual {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (E : ComplexSpace (layerFastDimension S)) (h : ℂ) : ℂ :=
  R.field ((x.1, x.2.1 + chargeTransform N K J x E h, x.2.2), E) -
    chargeFullDrift N K J x E h -
    h * deriv (fun s => chargeTransform N K J (s, x.2.1, x.2.2) E h) x.1 -
    deriv (fun y => chargeTransform N K J (x.1, y, x.2.2) E h) x.2.1 *
      chargeFullDrift N K J x E h -
    deriv (fun τ => chargeTransform N K J x (layerFlowFast S τ E) h) 0

/-- The complex slow-time room about the slow interval. -/
def layerTimeRoom (r : ℝ) : Set ℂ := {s | ∃ t ∈ Icc (0 : ℝ) 1, ‖s - (t : ℂ)‖ < r}

/-- The approximate solution at fast time `D`: the reduced drift solution `U`
in slow time `D / q`, transformed by the reduced transform at the actual
layers with inverse clock `1 / q`. -/
def reducedApprox {S : LayerSpec} {R : LayerRectification S} (N : LayerFormalNormalization R)
    (K J : ℕ) (U : ℂ → ℂ) (q : ℂ) (w : LayerBoundedPoint S) (D : ℂ) : ℂ :=
  U (D / q) + chargeTransform N K J (D / q, U (D / q), w.2.2.2) (layerFastProfile S q D w) q⁻¹

end Hilbert16.OneRateLayers
