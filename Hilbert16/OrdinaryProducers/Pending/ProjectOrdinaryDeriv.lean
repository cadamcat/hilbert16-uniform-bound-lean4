import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryProducers.SectionFamily
import Hilbert16.OrdinaryProducers.SectionRoom
/-! # Derivatives of a projected ordinary test -/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Hilbert16.Blueprint

/- Proof sketch. On `T.domain` (open) the value of `projectOrdinaryTest T` is
`complexOrdinaryProjection n ∘ T.value` (`projectOrdinaryTest`, SectionFamily.lean); `T.holomorphic`
gives differentiability at `z`, so its `deriv` is `complexOrdinaryProjection n (deriv T.value z)`
(`ContinuousLinearMap.hasFDerivAt.comp_hasDerivAt`). The projection drops the last coordinate
(`complexOrdinaryProjection_apply`), so in the sup norm its value is at most `‖deriv T.value z‖`
(`pi_norm_le_iff_of_nonneg`, `norm_le_pi_norm`).
source: 04-calculus.tex:46–62.
constants: none (factor 1). -/
/-- Dropping the last ordinary coordinate does not enlarge the derivative of an ordinary test's
value on its domain. Source: 04-calculus.tex:46–62. -/
theorem projectOrdinaryTest_deriv_le {n N : ℕ} (T : OrdinaryTest (n + 1) (0 : Space (n + 1)) N)
    (z : ℂ) (hz : z ∈ T.domain) :
    ‖deriv (projectOrdinaryTest T).value z‖ ≤ ‖deriv T.value z‖ := by
  have hdiff : HasDerivAt T.value (deriv T.value z) z :=
    ((T.holomorphic z hz).differentiableAt).hasDerivAt
  have hproj : HasDerivAt (fun w => complexOrdinaryProjection n (T.value w))
      (complexOrdinaryProjection n (deriv T.value z)) z :=
    (complexOrdinaryProjection n).hasFDerivAt.comp_hasDerivAt z hdiff
  have hval : (projectOrdinaryTest T).value =
      fun w => complexOrdinaryProjection n (T.value w) := rfl
  rw [hval, hproj.deriv]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (deriv T.value z))).2 fun j => ?_
  simpa [complexOrdinaryProjection_apply] using norm_le_pi_norm (deriv T.value z) j.castSucc

end Hilbert16.OrdinaryProducers
