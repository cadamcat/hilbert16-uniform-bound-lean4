import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexMarkedFieldBounds
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.PacketTests

/-!
# `ComplexRootFiniteJets`

One declaration of `Hilbert16.Blueprint.FlagCalculus.ComplexRootJets`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Common root-jet bounds and the small-factor inheritance for every
choice of marked source coordinates. Constants precede the actual fields,
trial orders and pointwise smallness functions.
Source: 04-calculus.tex:943–960. -/
structure ComplexRootFiniteJets {p q N : ℕ} {P : ComplexTubeEquation p q}
    {T : ComplexTubeTrial P N} (B : ComplexTubeRoot T) (r : ℕ) (C : ℝ) : Prop where
  bounded : ∀ word : List (ComplexDerivativeSlot p),
    0 < word.length → word.length ≤ r → ∀ y ∈ P.sourceDomain,
      ‖complexVectorJet word B.value y‖ ≤ C
  marked : ∀ (slots : Finset (ComplexDerivativeSlot p)) (small : ComplexSpace p → ℝ),
    ComplexMarkedFieldBounds P r slots small →
    ∀ word : List (ComplexDerivativeSlot p), word.length ≤ r →
    (∃ slot ∈ slots, slot ∈ word) → ∀ y ∈ P.sourceDomain,
      ‖complexVectorJet word B.value y‖ ≤ C * small y
