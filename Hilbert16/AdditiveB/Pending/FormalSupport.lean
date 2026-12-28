import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.PrimitiveModels
/-! # Supports of the formal residual coefficients -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Unfold `residualFormalCoeffs S kind μ j x = residualFormalOuter S (j + 1) kind μ j x
= residualFormalInner S j (residualFormalOuter S j) (|μ| + 1) kind μ j x`. Show by induction on `N`
that for `N ≤ |μ|` the inner array at `(kind, μ, j)` is the outer one, which is `0` at order `j`
(induction on the outer order: `residualFormalOuter S 0 = 0`, and the inner steps of order `j' < j`
do not touch order `j`), and that the step `N = |μ|` writes `residualFormalNext S _ kind μ j x`.
Then `residualFormalNext` is `0` by its first `if` (transformation, `Δ = 0`) or by the failed
condition of the balanced branch (drift). -/
/-- The formal transformation coefficients vanish on balanced indices, and the formal drift
vanishes on indices of zero left charge or nonzero imbalance.
Source: `06-additive.tex:252–272`. -/
theorem residualFormalCoeffs_support (S : AdditiveBSpec) :
    (∀ μ j x, additiveImbalance S μ = 0 → residualFormalCoeffs S true μ j x = 0) ∧
    (∀ μ j x, additiveLeftCharge S μ = 0 ∨ additiveImbalance S μ ≠ 0 →
      residualFormalCoeffs S false μ j x = 0) := by
  constructor
  · intro μ j x h
    simp [residualFormalCoeffs, residualFormalOuter, residualFormalInner,
      residualFormalStep, residualFormalNext, h]
  · intro μ j x h
    rcases h with hleft | himb
    · simp [residualFormalCoeffs, residualFormalOuter, residualFormalInner,
        residualFormalStep, residualFormalNext, hleft]
    · simp [residualFormalCoeffs, residualFormalOuter, residualFormalInner,
        residualFormalStep, residualFormalNext, himb]

end Hilbert16.AdditiveB
