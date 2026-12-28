import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.DerivItemLists
import Hilbert16.IndependentDerivatives.Pending.BaseItemBudget
import Hilbert16.IndependentDerivatives.Pending.BaseItemNhds
noncomputable section

namespace Hilbert16.IndependentDerivatives

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Sketch. Mirror `derivItemLists_nhds` (Pending/DerivItemListsFacts.lean) with `IsOpen`, using
`ItemDomainLists.baseTransition_open`, `baseLabel_open`, `baseUse_open`
(Blueprint/FlagCalculus/DemandItemFits.lean).
source: 03-separation.tex:91–112; 04-calculus.tex:46–77.
constants: none. -/
/-- Every listed domain is open.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem derivItemLists_open (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (tree : PacketTree m n b) :
    (∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)),
      U ∈ derivTransitionLists C X tree t → IsOpen U) ∧
    (∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ derivUseLists C X u → IsOpen U) := by
  have hUse : ∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ derivUseLists C X u → IsOpen U := by
    intro u U h
    simp only [derivUseLists, List.mem_append] at h
    rcases h with (h | h) | h
    · exact ItemDomainLists.baseUse_open C X u U h
    · exact ItemDomainLists.baseLabel_open C X (u.sign, u.label) U h
    · split at h
      · exact ItemDomainLists.baseUse_open C X (derivOwnBandUse u ‹_›) U h
      · simp at h
  constructor
  · intro t U h
    simp only [derivTransitionLists, List.mem_append] at h
    rcases h with h | h
    · exact ItemDomainLists.baseTransition_open C X t U h
    · obtain ⟨u, -, hu⟩ := List.mem_flatMap.mp h
      exact hUse u U hu
  · exact hUse

/-- Every listed domain of a label pair is open.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem derivLabelLists_open (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)) (hU : U ∈ derivLabelLists C X x) :
    IsOpen U := by
  rw [derivLabelLists, List.mem_append] at hU
  rcases hU with h | h
  · exact ItemDomainLists.baseLabel_open C X x U h
  · split at h
    · exact ItemDomainLists.baseUse_open C X _ U h
    · exact (List.not_mem_nil h).elim

end Hilbert16.IndependentDerivatives
