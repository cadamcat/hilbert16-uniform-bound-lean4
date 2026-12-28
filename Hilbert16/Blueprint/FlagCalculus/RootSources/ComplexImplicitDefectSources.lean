import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexTubeField
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorDefect
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.PacketTests

/-!
# `ComplexImplicitDefectSources`

One declaration of `Hilbert16.Blueprint.FlagCalculus.RootSources`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Actual ambient differentiated defect terms evaluated at the root.
The source labels, supports, costs and precision are retained individually.
No differentiated defect of the unknown graph is an input.
Source: 04-calculus.tex:960–969. -/
structure ComplexImplicitDefectSources {p q N : ℕ} {P : ComplexTubeEquation p q}
    {T : ComplexTubeTrial P N} (B : ComplexTubeRoot T) (r count : ℕ) (A : ℝ) where
  prefactor_positive : 0 < A
  active : Fin count → Set (ComplexSpace p)
  cost : Fin count → ComplexSpace p → ℝ
  cost_positive : ∀ a y, y ∈ P.sourceDomain → y ∈ active a → 0 < cost a y
  precision : Fin count → ℝ
  precision_positive : ∀ a, 0 < precision a
  term : Fin (p + q) → List (ComplexDerivativeSlot (p + q)) →
    Fin count → ComplexSpace p → ComplexSpace q
  supported : ∀ h word, word.length ≤ r → ∀ a,
    Function.support (term h word a) ⊆ active a
  bound : ∀ h word, word.length ≤ r → ∀ a y, y ∈ P.sourceDomain →
    ‖term h word a y‖ ≤ A * Real.exp (-precision a * cost a y)
  exact_defect : ∀ h word, word.length ≤ r → ∀ y ∈ P.sourceDomain,
    complexVectorJet word (complexVectorDefect h (complexTubeField P))
      (Fin.append y (B.value y)) = ∑ a, term h word a y
