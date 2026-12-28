import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexTubeField
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexTubeSourceSlot
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.PacketTests

/-!
# `ComplexMarkedFieldBounds`

One declaration of `Hilbert16.Blueprint.FlagCalculus.ComplexRootJets`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- A marked ambient derivative contains a specified source slot. Its
small factor is numerical at the source input; no derivative of that
factor is assumed. All unknown coordinates are still independent.
Source: 04-calculus.tex:953–960. -/
structure ComplexMarkedFieldBounds {p q : ℕ} (P : ComplexTubeEquation p q)
    (r : ℕ) (marked : Finset (ComplexDerivativeSlot p)) (small : ComplexSpace p → ℝ) : Prop where
  nonnegative : ∀ y ∈ P.sourceDomain, 0 ≤ small y
  le_one : ∀ y ∈ P.sourceDomain, small y ≤ 1
  derivative : ∀ word : List (ComplexDerivativeSlot (p + q)), word.length ≤ r →
    (∃ slot ∈ marked, complexTubeSourceSlot slot ∈ word) →
    ∀ y ∈ P.sourceDomain, ∀ x, (y, x) ∈ P.tube →
      ‖complexVectorJet word (complexTubeField P) (Fin.append y x)‖ ≤ small y
