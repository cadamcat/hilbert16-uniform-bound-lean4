import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningFormalCorrection
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Retest.FormalArray

/-!
# `OwningRootExpansion`

One declaration of `Hilbert16.Blueprint.FlagCalculus.OwningApproximation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- A genuine finite truncation of the formal correction, with its actual
outer coefficient functions and the unaltered current inner-root rate.
Source: 04-calculus.tex:1006–1017,1033–1062. -/
structure OwningRootExpansion {p q N N' : ℕ} {P Q : ComplexTubeEquation p q}
    {T : ComplexTubeTrial P N} {U : ComplexTubeTrial Q N'}
    (B : ComplexTubeRoot T) (D : ComplexTubeRoot U) where
  formal : OwningFormalCorrection p q
  terms : Finset ℝ
  positive : ∀ a ∈ terms, 0 < a
  rate : (ComplexSpace p × ComplexSpace q) → ℂ
  coefficient : ℝ → (ComplexSpace p × ComplexSpace q) → ComplexSpace q
  coefficient_identity : ∀ a ∈ terms, ∀ y ∈ P.sourceDomain, ∀ j,
    formal.solution.correction.coeff (owningExponent a) j y = coefficient a (y, D.value y) j
