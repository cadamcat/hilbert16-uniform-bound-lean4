import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.TransitionWindowDomainsFinite
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.JointFrameLists
import Hilbert16.Retest.FormalArray
noncomputable section

namespace Hilbert16.RawPackets

open Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Sketch. Mirror the first three parts of `jointFrameLists_facts` (same directory) with `IsOpen`: context
entries by `C.transitionDomains_open` etc., member entries by `(M i).transitionDomains_open` etc.,
window and terminal domains by `PacketRequest.transitionWindowDomains_open`,
`labelTerminalDomains_open` (Blueprint/FlagCalculus/DemandItemFits.lean).
source: 03-separation.tex:91–112; 04-calculus.tex:46–77.
constants: none. -/
/-- The window domains of a transition on the context tree with the coefficients of a member
are open. -/
private theorem jfl_jointWindow_open (C M : PacketCore Tag F n b) (t : TransitionRequest m)
    (U : Set (ComplexSpace n)) (hU : U ∈ transitionWindowDomainsIn C M t) :
    IsOpen U := by
  unfold transitionWindowDomainsIn at hU
  split at hU
  · rename_i hfinite
    have hmem : U ∈ hfinite.toFinset := Finset.mem_toList.mp hU
    rw [Set.Finite.mem_toFinset] at hmem
    obtain ⟨sign, α, hα, a, _, _, rfl⟩ := hmem
    exact (M.coefficient sign (α.terminalExponent hα)).domain_open
  · simp at hU

/-- Every listed domain is open.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem jointFrameLists_open {β : Type} [Fintype β] (C : PacketCore Tag F n b)
    (M : β → PacketCore Tag F n b) :
    (∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)),
      U ∈ jointTransitionDomains C M t → IsOpen U) ∧
    (∀ (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)),
      U ∈ jointLabelDomains C M x → IsOpen U) ∧
    (∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ jointUseDomains C M u → IsOpen U) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t U hU
    unfold jointTransitionDomains at hU
    rcases List.mem_append.mp hU with hU | hU
    · exact C.transitionDomains_open t U hU
    · obtain ⟨i, _, hU⟩ := List.mem_flatMap.mp hU
      rcases List.mem_append.mp hU with hU | hU
      · exact jfl_jointWindow_open C (M i) t U hU
      · exact ItemDomainLists.baseTransition_open (M i) ItemDomainLists.empty t U hU
  · intro x U hU
    unfold jointLabelDomains at hU
    rcases List.mem_append.mp hU with hU | hU
    · exact C.labelDomains_open x U hU
    · obtain ⟨i, _, hU⟩ := List.mem_flatMap.mp hU
      exact ItemDomainLists.baseLabel_open (M i) ItemDomainLists.empty x U hU
  · intro u U hU
    unfold jointUseDomains at hU
    rcases List.mem_append.mp hU with hU | hU
    · exact C.useDomains_open u U hU
    · obtain ⟨i, _, hU⟩ := List.mem_flatMap.mp hU
      exact ItemDomainLists.baseUse_open (M i) ItemDomainLists.empty u U hU

end Hilbert16.RawPackets
