import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.TaylorRaws
/-! # Background provenance of transition uses -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Every background transition use retains its background-atlas provenance.
Source: 04-calculus.tex:292–306,315–354. -/
theorem backgroundTransitionUses_background {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (γ : Space m) (t : TransitionRequest m) {u : PacketDomainUse m}
    (hu : u ∈ backgroundTransitionUses C γ t) : u.backgroundNode ≠ none := by
  unfold backgroundTransitionUses at hu
  rcases List.mem_append.mp hu with zeroChildren | factorChildren
  · obtain ⟨_, _, listed⟩ := List.mem_flatMap.mp zeroChildren
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp listed
    exact Option.some_ne_none _
  · obtain ⟨_, _, listed⟩ := List.mem_flatMap.mp factorChildren
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp listed
    exact Option.some_ne_none _

#print axioms backgroundTransitionUses_background

end Hilbert16.ExponentialMonomial
