import Hilbert16.AdditiveA.FormalParts
import Hilbert16.AdditiveA.Pending.RatioExp
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Definitions for the comparison of neighboring outer anchors

The comparison path runs along the real axis from one vertex side of a
lateral polygon to the other, passing the inner obstacle through the apex
`± i q`. Along it, solutions of the lateral equation and of its linearization
are transported relative to one exponential factor, the exponential of a
primitive of the diagonal coefficient; the remaining error has relative size
`C / |w|`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The apex direction of the inner detour of the upper or lower polygon. -/
def lateralApex (upper : Bool) : ℂ := if upper then Complex.I else -Complex.I

/-- A common bound for the absolute values of all slow weights. -/
def profileWeightSum (S : SlowProfileList) : ℝ :=
  ∑ i : Fin (S.count + 1), |(additiveSlowWeight S i : ℝ)|

/-- A chosen bound for powers of ratios against exponential decay. -/
def neighborRatioBound : ℝ → ℝ := Classical.choose exists_ratio_rpow_le_exp

theorem neighborRatioBound_spec (C : ℝ) (hC : 0 ≤ C) :
    1 ≤ neighborRatioBound C ∧ ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      (b / a) ^ C ≤ neighborRatioBound C * Real.exp (3 / 4 * (b - a)) :=
  Classical.choose_spec exists_ratio_rpow_le_exp C hC

/-- The state Lipschitz constant of the field, in units of the state radius. -/
def neighborLipschitz (D : AdditiveARoomData) : ℝ := 2 * max D.boundRatio 0

/-- The growth bound of the linearized characteristics along the comparison path. -/
def neighborCharacteristicBound (D : AdditiveARoomData) : ℝ :=
  neighborRatioBound (neighborLipschitz D) ^ 2 * Real.exp (8 * neighborLipschitz D)

/-- The fraction of the lateral state radius on which fiber changes are compared. -/
def neighborFiberFraction (D : AdditiveARoomData) : ℝ :=
  1 / (4 * neighborCharacteristicBound D)

/-- Transport between two points: every function whose derivative differs
from `μ' f` by at most `C / |w| · |f|` on `V` grows at most by
`exp (Re (μ ζ₂ - μ ζ₁)) γ` from `ζ₁` to `ζ₂`, and back. -/
def PathTransport (μ μ' : ℂ → ℂ) (C : ℝ) (V : Set ℂ) (ζ₁ ζ₂ : ℂ) (γ : ℝ) : Prop :=
  0 ≤ γ ∧ ∀ f f' : ℂ → ℂ, (∀ ζ ∈ V, HasDerivAt f (f' ζ) ζ) →
    (∀ ζ ∈ V, ‖f' ζ - μ' ζ * f ζ‖ ≤ C / ‖ζ‖ * ‖f ζ‖) →
    ‖f ζ₂‖ ≤ ‖f ζ₁‖ * Real.exp ((μ ζ₂ - μ ζ₁).re) * γ ∧
      ‖f ζ₁‖ ≤ ‖f ζ₂‖ * Real.exp (-(μ ζ₂ - μ ζ₁).re) * γ

end Hilbert16.AdditiveA
