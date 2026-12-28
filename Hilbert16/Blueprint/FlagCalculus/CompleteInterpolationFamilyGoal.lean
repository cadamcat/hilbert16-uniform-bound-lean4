import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.HigherInterpolationBounds
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.Systems
/-! # Controlled later requests on the original selected interpolants -/

namespace Hilbert16.Blueprint

/-- Every fixed later ordinary order admits a common vanishing jet modulus
for the SAME selected finite interpolants on their complete original real
domains. Constants may depend on this later order. Return times remain
individual. Source: 04-calculus.tex:751–786. -/
def CompleteInterpolationFamilyStatement : Prop :=
  ∀ (n : ℕ) (b : Space n) (Q : OrdinaryInterpolationRequest n b)
    (S : OrdinaryInterpolationScheme Q), S.scale ≤ 1 →
    ∀ (ι : Type) (inputs : OrdinaryInterpolationFamilyInput S ι)
      (U : ControlledOrdinaryInterpolants inputs) (N : ℕ),
      ∃ V : ControlledFamily ι n b N,
        (∀ i, V.test i = U.completeTest i N) ∧ V.backgroundCount = 0 ∧
        V.commonBound = S.constant

end Hilbert16.Blueprint
