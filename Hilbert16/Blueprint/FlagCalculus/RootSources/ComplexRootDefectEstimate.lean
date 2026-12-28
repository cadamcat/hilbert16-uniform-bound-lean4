import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorDefect
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.RootSources.ComplexImplicitDefectSources
import Hilbert16.Blueprint.PacketTests

/-!
# `ComplexRootDefectEstimate`

One declaration of `Hilbert16.Blueprint.FlagCalculus.RootSources`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Each differentiated root defect is a sum of the same finite sources.
Common bounded coefficients alter only the prefactor, leaving the actual
cost, positive precision and support for each label unchanged.
Source: 04-calculus.tex:960–969. -/
structure ComplexRootDefectEstimate {p q N r count : ℕ} {P : ComplexTubeEquation p q}
    {T : ComplexTubeTrial P N} {B : ComplexTubeRoot T} {A : ℝ}
    (S : ComplexImplicitDefectSources B r count A) (C : ℝ) where
  source : Fin p → (word : List (ComplexDerivativeSlot p)) → word.length ≤ r →
    Fin count → ComplexSpace p → ComplexSpace q
  supported : ∀ h word hw a, Function.support (source h word hw a) ⊆ S.active a
  bound : ∀ h word hw a y, y ∈ P.sourceDomain →
    ‖source h word hw a y‖ ≤ C * A * Real.exp (-S.precision a * S.cost a y)
  exact_defect : ∀ h word hw y, y ∈ P.sourceDomain →
    complexVectorJet word (complexVectorDefect h B.value) y = ∑ a, source h word hw a y
