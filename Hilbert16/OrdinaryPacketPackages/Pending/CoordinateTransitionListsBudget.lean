import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.TransitionWindowDomainsFinite
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Pending.BaseItemBudget
import Hilbert16.OrdinaryPacketPackages.Coordinate.Items
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceCuts
import Hilbert16.Retest.FormalArray
/-! # The transition lists of the coordinate core grow with the budget -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The window domains of a transition grow with its budget. A member of the window list gives the
finiteness of its set and membership in it; the set at the larger budget is finite by
`PacketRequest.transitionWindowDomains_finite`. -/
private theorem window_budget_mono (C : PacketCore Tag F n b)
    (t : TransitionRequest m) (B : ℝ) (hB : t.budget ≤ B) (U : Set (ComplexSpace n))
    (hU : U ∈ PacketRequest.transitionWindowDomains C t) :
    U ∈ PacketRequest.transitionWindowDomains C { t with budget := B } := by
  have hfin := PacketRequest.transitionWindowDomains_finite C { t with budget := B }
  unfold PacketRequest.transitionWindowDomains at hU ⊢
  simp only [hfin, ↓reduceDIte]
  rw [Finset.mem_toList, Set.Finite.mem_toFinset]
  split_ifs at hU with h
  · rw [Finset.mem_toList, Set.Finite.mem_toFinset] at hU
    obtain ⟨sign, α, hα, a, ha, hcond, rfl⟩ := hU
    refine ⟨sign, α, hα, a, ?_, hcond, rfl⟩
    show a < max 0 B + 1
    exact lt_of_lt_of_le ha (by linarith [max_le_max (le_refl (0 : ℝ)) hB])
  · simp at hU

/-- The base list of a transition grows with its budget. It repeats the lemma
`ItemDomainLists.baseTransition_budget` with a proof that uses no unfinished declaration. -/
private theorem baseTransition_budget_copy (C : PacketCore Tag F n b) (X : ItemDomainLists m n b) :
    ∀ (t : TransitionRequest m) (B : ℝ) (U : Set (ComplexSpace n)), t.budget ≤ B →
      U ∈ X.baseTransition C t → U ∈ X.baseTransition C { t with budget := B } := by
  intro t B U hB hU
  simp only [ItemDomainLists.baseTransition, List.mem_append] at hU ⊢
  rcases hU with (hW | hD) | hX
  · exact Or.inl (Or.inl (window_budget_mono C t B hB U hW))
  · exact Or.inl (Or.inr (C.transitionDomains_budget t B U hB hD))
  · exact Or.inr (X.transition_budget t B U hB hX)

/- Proof sketch. Unfold `coordinateTransitionLists` and split with `List.mem_append`. The base list
of the transition grows with the budget by `ItemDomainLists.baseTransition_budget C
ItemDomainLists.empty t B U hB` (IndependentDerivatives/Pending/BaseItemBudget.lean). The pair part
does not read the budget: `coordinateTransitionPair { t with budget := B }` is
`coordinateTransitionPair t` (`rfl`: the two uses read only the sign, band and prefix), so the
same membership holds.
source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,101–158.
constants: none. -/
/-- A larger budget at the same sign, band and prefix lists every domain that the coordinate core
lists for the smaller one.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,101–158. -/
theorem coordinateTransitionLists_budget (C : PacketCore Tag F n b) :
    ∀ (t : TransitionRequest m) (B : ℝ) (U : Set (ComplexSpace n)), t.budget ≤ B →
      U ∈ coordinateTransitionLists C t → U ∈ coordinateTransitionLists C { t with budget := B } := by
  intro t B U hB hU
  unfold coordinateTransitionLists at hU ⊢
  rw [List.mem_append] at hU ⊢
  rcases hU with hBase | hPair
  · exact Or.inl (baseTransition_budget_copy C (coordinateSourceLists C) t B U hB hBase)
  · exact Or.inr hPair

end Hilbert16.OrdinaryPacketPackages
