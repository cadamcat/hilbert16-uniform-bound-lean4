import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.PacketTests

/-!
# `ComplexRootSeamEstimate`

One declaration of `Hilbert16.Blueprint.FlagCalculus.RootSeams`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Actual independently differentiated graph differences, with the
same supplied transition precision and a uniform multiplier. -/
def ComplexRootSeamEstimate {p q N N' : ℕ} {P Q : ComplexTubeEquation p q}
    {T : ComplexTubeTrial P N} {U : ComplexTubeTrial Q N'}
    (B : ComplexTubeRoot T) (D : ComplexTubeRoot U) (r : ℕ)
    (error : ComplexSpace p → ℝ) (C : ℝ) : Prop :=
  ∀ word : List (ComplexDerivativeSlot p), word.length ≤ r → ∀ y ∈ P.sourceDomain,
    ‖complexVectorJet word B.value y - complexVectorJet word D.value y‖ ≤ C * error y
