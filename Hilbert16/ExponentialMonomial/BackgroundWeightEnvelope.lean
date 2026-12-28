import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.PacketCalculus.SourceChildEvaluations
/-! # A finite envelope for weighted background children -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

/-- Sum the explicit Leibniz prefactors over the predetermined deep source
children, atlases, original transitions and requested words. The list is fixed
before choosing a family member or a cutoff inside the deep expansion.
Source: 04-calculus.tex:299–308. -/
def displayedBackgroundWeightEnvelope {Tag : Type} {m n k : ℕ}
    (F : FlagSignature m k) {b : Space n} (C : PacketCore Tag F n b) (γ : Space m)
    (R : PacketRequest m n k b) (Bweight K : ℝ) : ℝ :=
  1 + (R.transitions.flatMap fun t =>
    (List.finRange m).flatMap fun l =>
      (sourcePrefixTruncation (C.backgroundAtlas l).tree t.sign t.band 0
        (max 0 t.budget + displayedTransitionDepth C γ t)).terms.toList.flatMap fun a =>
          R.derivatives.toList.map fun word =>
            polySourceChildWeightFactor F t.band a Bweight |K| word).sum

end Hilbert16.ExponentialMonomial
