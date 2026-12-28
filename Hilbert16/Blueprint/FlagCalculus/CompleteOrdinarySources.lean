import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolationFamily
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.Pending.CompleteOrdinaryAllScales
import Hilbert16.Blueprint.Systems
/-! # Complete future controls on the original selected ordinary functions -/

namespace Hilbert16.Blueprint

/-- Retain the exact original finite-order source interface using the
same selected functions. Source: 04-calculus.tex:34–42,751–786. -/
theorem completeOrdinarySourceFamily {n : ℕ} {b : Space n}
    {Q : OrdinaryInterpolationRequest n b} {S : OrdinaryInterpolationScheme Q}
    (hscale : S.scale ≤ 1) {ι : Type} {inputs : OrdinaryInterpolationFamilyInput S ι}
    (U : ControlledOrdinaryInterpolants inputs) (N : ℕ) :
    ∃ V : ControlledFamily ι n b N, ∃ bound : ℝ, 0 < bound ∧
      (∀ i, V.test i = U.completeTest i N) ∧
      ∀ i j a, a ≤ N → ∀ u : ℝ,
        ‖realJet a (fun v => ((V.test i).real_reference v j : ℂ)) u‖ ≤ bound := by
  exact complete_ordinary_source_family_all_scales U N

end Hilbert16.Blueprint
