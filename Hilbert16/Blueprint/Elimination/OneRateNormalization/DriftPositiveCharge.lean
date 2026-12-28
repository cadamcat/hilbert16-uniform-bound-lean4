import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalEquations
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerImbalance
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRightCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `LayerFormalNormalization.drift_positive_charge`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

end Elimination

namespace Packages

open Elimination

end Packages

namespace Elimination

/-- A surviving layer drift retains equal strictly positive integer
charges. The zero fast coefficient cannot produce a drift insertion. -/
theorem LayerFormalNormalization.drift_positive_charge {S : LayerSpec}
    {R : LayerRectification S} (N : LayerFormalNormalization R) (j : ℕ)
    (μ : LayerFastIndex S) (x : OneRatePoint S.ordinaryDimension)
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    (h : N.drift j μ x ≠ 0) :
    0 < layerLeftCharge S μ ∧ layerLeftCharge S μ = layerRightCharge S μ := by
  have hl : layerLeftCharge S μ ≠ 0 := by
    intro hz
    exact h (N.equations.drift_support j μ x hx (Or.inl hz))
  have hd : layerImbalance S μ = 0 := by
    by_contra hn
    exact h (N.equations.drift_support j μ x hx (Or.inr hn))
  refine ⟨Nat.pos_of_ne_zero hl, ?_⟩
  have hi := sub_eq_zero.mp hd
  exact_mod_cast hi.symm
