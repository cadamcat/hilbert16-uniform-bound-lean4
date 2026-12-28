import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.PrimitiveModels
/-! # Profile Taylor coefficients of the inner entries and their infinite-anchor limits -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : AdditiveASpec}

/-- The Taylor coefficient of order `α` in the profile ratio at `0` of the inner entry at the anchor `R`. -/
def innerTaylor (L : AdditiveALateralLinearization S) (inv : Bool) (m : ℕ) (upper : Bool) (R : ℝ) (α : ℕ)
    (q : ℂ) (y : AdditiveABoundedPoint S) : ℂ :=
  iteratedDeriv α (fun z => innerEntry L inv m upper R q z y) 0 / (α.factorial : ℂ)

/-- The infinite-anchor profile jet: the limit of the Taylor coefficients at the anchors `2 ^ k`. -/
def innerJet (L : AdditiveALateralLinearization S) (inv : Bool) (m : ℕ) (upper : Bool) (α : ℕ) (q : ℂ)
    (y : AdditiveABoundedPoint S) : ℂ :=
  limUnder atTop (fun k : ℕ => innerTaylor L inv m upper ((2 : ℝ) ^ k) α q y)

end Hilbert16.AdditiveA
