import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexTubeField
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.PacketTests

/-!
# `ComplexRootFieldBounds`

One declaration of `Hilbert16.Blueprint.FlagCalculus.ComplexRootJets`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Bounds on all requested independent ambient jets throughout the
whole unknown tube, with one bound on the fixed inverse linearization.
The next ambient order pays comparisons between two nearby roots.
Source: 04-calculus.tex:889–900,943–967,987–996. -/
structure ComplexRootFieldBounds {p q : ℕ} (P : ComplexTubeEquation p q)
    (r : ℕ) (M L : ℝ) : Prop where
  inverse : ‖P.linearization.symm.toContinuousLinearMap‖ ≤ L
  derivative : ∀ word : List (ComplexDerivativeSlot (p + q)),
    0 < word.length → word.length ≤ r + 1 → ∀ y ∈ P.sourceDomain, ∀ x,
    (y, x) ∈ P.tube → ‖complexVectorJet word (complexTubeField P) (Fin.append y x)‖ ≤ M
