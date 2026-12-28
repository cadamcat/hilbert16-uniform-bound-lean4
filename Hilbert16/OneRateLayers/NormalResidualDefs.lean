import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Pure and mixed parts of the reduced transform

A fast monomial is pure when one of its sides is absent. Pure monomials are
retained for every charge budget. The reduced transform splits into its pure
one-side tails, which are small on a fixed fast disk, and its mixed retained
monomials, which carry the layer exponential on the trajectory but need not be
small on the fast disk. The truncated residual expands the rectified field in
the mixed increment through the charge budget.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The multi-index Taylor coefficient at the origin. -/
def multiTaylorCoefficient {m : ℕ} (f : ComplexSpace m → ℂ) (α : Fin m → ℕ) : ℂ :=
  complexProfileJet ((List.finRange m).flatMap fun i => List.replicate (α i) i) f 0 /
    ∏ i, ((α i).factorial : ℂ)

/-- A fast multi-index is pure when its left part or its right part vanishes. -/
def chargePure (S : LayerSpec) (μ : LayerFastIndex S) : Prop :=
  (∀ i, μ (Fin.castAdd S.right.count i) = 0) ∨ (∀ i, μ (Fin.natAdd S.left.count i) = 0)

instance (S : LayerSpec) (μ : LayerFastIndex S) : Decidable (chargePure S μ) := by
  unfold chargePure; infer_instance

/-- The pure one-side tails of the canonical transform, truncated at slow
order `J`. -/
def chargePureTransform {S : LayerSpec} {R : LayerRectification S} (N : LayerFormalNormalization R)
    (J : ℕ) (x : OneRatePoint S.ordinaryDimension) (E : ComplexSpace (layerFastDimension S))
    (h : ℂ) : ℂ :=
  ∑ j ∈ Finset.range J, h ^ j * ∑' μ : LayerFastIndex S,
    if chargePure S μ then N.transform j μ x * fastMonomial E μ else 0

/-- The mixed retained monomials of the canonical transform, truncated at slow
order `J`. -/
def chargeMixedTransform {S : LayerSpec} {R : LayerRectification S} (N : LayerFormalNormalization R)
    (K J : ℕ) (x : OneRatePoint S.ordinaryDimension) (E : ComplexSpace (layerFastDimension S))
    (h : ℂ) : ℂ :=
  ∑ j ∈ Finset.range J, h ^ j * ∑' μ : LayerFastIndex S,
    if chargeRetained S K μ ∧ ¬ chargePure S μ then N.transform j μ x * fastMonomial E μ else 0

/-- The truncated residual: the rectified field expanded about the purely
transformed state in the mixed increment through degree `K`, minus the drift,
the weighted slow derivative, the state derivative times the drift and the
layer-flow derivative of the transform. -/
def layerTruncatedResidual {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (E : ComplexSpace (layerFastDimension S)) (h : ℂ) : ℂ :=
  (∑ i ∈ Finset.range (K + 1),
      iteratedDeriv i (fun z => R.field ((x.1, z, x.2.2), E)) (x.2.1 + chargePureTransform N J x E h) *
        chargeMixedTransform N K J x E h ^ i / (i.factorial : ℂ)) -
    chargeFullDrift N K J x E h -
    h * deriv (fun s => chargeTransform N K J (s, x.2.1, x.2.2) E h) x.1 -
    deriv (fun y => chargeTransform N K J (x.1, y, x.2.2) E h) x.2.1 *
      chargeFullDrift N K J x E h -
    deriv (fun τ => chargeTransform N K J x (layerFlowFast S τ E) h) 0

end Hilbert16.OneRateLayers
