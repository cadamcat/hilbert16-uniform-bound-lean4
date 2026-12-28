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
import Hilbert16.Retest.FormalArray
/-!
# The base lists of a transition grow with its budget

Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The window domains of a transition at a budget are contained in those at every larger budget.
The window list is a `dite` on the finiteness of its set, so a member of the list gives both the
finiteness of the set and membership in it; the larger budget's set is finite by
`PacketRequest.transitionWindowDomains_finite`.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,101–158. -/
private theorem transitionWindowDomains_budget_mono (C : PacketCore Tag F n b)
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

/- Proof sketch. `List.mem_append` on the three parts. Window part: both window sets are finite
(`PacketRequest.transitionWindowDomains_finite C t` and at `{ t with budget := B }`), so membership in the lists is
membership in the sets (`Set.Finite.mem_toFinset`, `Finset.mem_toList`); a child `a < max 0 t.budget + 1` is below
`max 0 B + 1` (`max_le_max le_rfl hB`), and sign, band and prefix are unchanged. Own part: `C.transitionDomains_budget`.
Listed part: `X.transition_budget`.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127. -/
/-- The base list of a transition at a budget is contained in its base list at every larger budget.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127. -/
theorem ItemDomainLists.baseTransition_budget (C : PacketCore Tag F n b) (X : ItemDomainLists m n b) :
    ∀ (t : TransitionRequest m) (B : ℝ) (U : Set (ComplexSpace n)), t.budget ≤ B →
      U ∈ X.baseTransition C t → U ∈ X.baseTransition C { t with budget := B } := by
  intro t B U hB hU
  simp only [ItemDomainLists.baseTransition, List.mem_append] at hU ⊢
  rcases hU with (hW | hD) | hX
  · exact Or.inl (Or.inl (transitionWindowDomains_budget_mono C t B hB U hW))
  · exact Or.inl (Or.inr (C.transitionDomains_budget t B U hB hD))
  · exact Or.inr (X.transition_budget t B U hB hX)

end Hilbert16.Blueprint
