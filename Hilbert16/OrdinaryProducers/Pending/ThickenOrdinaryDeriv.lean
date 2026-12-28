import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRoom
import Hilbert16.OrdinaryProducers.SectionTest
/-! # Derivatives of an ordinary test on the zero section -/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Hilbert16.Blueprint

/- Proof sketch. On `T.domain` (open) the value of `thickenOrdinaryTest T` is
`complexOrdinarySection n ∘ T.value` (`thickenOrdinaryTest`); `T.holomorphic` gives differentiability at
`z`, so its `deriv` is `complexOrdinarySection n (deriv T.value z)`
(`ContinuousLinearMap.hasFDerivAt.comp_hasDerivAt`). The section inserts a zero last coordinate and
keeps the others (SectionPullback.lean:32), so in the sup norm `‖complexOrdinarySection n v‖ = ‖v‖`
(`pi_norm_le_iff_of_nonneg`, `Fin.lastCases`, `norm_le_pi_norm`); `≤` suffices.
source: 04-calculus.tex:46–62.
constants: none (factor 1). -/
/-- The zero-section thickening keeps the size of the derivative of an ordinary test's value on its
domain. Source: 04-calculus.tex:46–62. -/
theorem thickenOrdinaryTest_deriv_le {n N : ℕ} (T : OrdinaryTest n (0 : Space n) N) (z : ℂ)
    (hz : z ∈ T.domain) :
    ‖deriv (thickenOrdinaryTest T).value z‖ ≤ ‖deriv T.value z‖ := by
  have hd : DifferentiableAt ℂ T.value z := (T.holomorphic z hz).differentiableAt
  have hcomp : HasDerivAt (complexOrdinarySection n ∘ T.value)
      (complexOrdinarySection n (deriv T.value z)) z :=
    (complexOrdinarySection n).hasFDerivAt.comp_hasDerivAt z hd.hasDerivAt
  change ‖deriv (complexOrdinarySection n ∘ T.value) z‖ ≤ ‖deriv T.value z‖
  rw [hcomp.deriv, complexOrdinarySection_norm]

end Hilbert16.OrdinaryProducers
