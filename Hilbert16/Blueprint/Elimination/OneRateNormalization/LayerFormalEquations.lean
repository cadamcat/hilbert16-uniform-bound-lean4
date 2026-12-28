import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerComposition
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerDriftProduct
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalArray
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerImbalance
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `LayerFormalEquations`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Exact balanced projection and imbalance equations, coefficient by
coefficient in the independent slow variable and fast monomials.
Source: `07-regular.tex:184–236`. -/
structure LayerFormalEquations {S : LayerSpec} (R : LayerRectification S)
    (U : Set (OneRatePoint S.ordinaryDimension)) (t C : LayerFormalArray S) : Prop where
  transform_balanced : ∀ j μ x, x ∈ U → layerImbalance S μ = 0 → t j μ x = 0
  drift_support : ∀ j μ x, x ∈ U →
    layerLeftCharge S μ = 0 ∨ layerImbalance S μ ≠ 0 → C j μ x = 0
  drift_equation : ∀ j μ x, x ∈ U → C j μ x =
    if layerImbalance S μ = 0 then layerComposition R t j μ x else 0
  transform_equation : ∀ j μ x, x ∈ U → layerImbalance S μ ≠ 0 →
    (layerImbalance S μ : ℂ) * t j μ x = layerComposition R t j μ x -
      layerDriftProduct S t C j μ x -
        if j = 0 then 0 else deriv (fun s => t (j - 1) μ (s, x.2.1, x.2.2)) x.1
