import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
/-!
# The base lists of an item are germ neighbourhoods

Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Each base list is an append of three lists (`List.mem_append`). The window and label lists list
coefficient domains of `C`: `transitionWindowDomains` is `h.toFinset.toList` of a set of domains or `[]`
(`Set.Finite.mem_toFinset`), `labelTerminalDomains` a singleton or `[]`; a coefficient domain is open and contains the
germ point (`OrdinaryCoefficient.domain_open`, `contains_germ`), so `IsOpen.mem_nhds`. The base core's own lists:
`C.transitionDomains_nhds`, `C.labelDomains_nhds`, `C.useDomains_nhds`. The listed ones: `X.transition_nhds`,
`X.label_nhds`, `X.use_nhds`.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127. -/
/-- A coefficient domain of a packet core is an open neighbourhood of the germ point.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/
private theorem baseTerminalDomain_nhds (C : PacketCore Tag F n b) (x : Bool × PacketLabel m)
    (U : Set (ComplexSpace n)) (hU : U ∈ PacketRequest.labelTerminalDomains C x) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  unfold PacketRequest.labelTerminalDomains at hU
  split_ifs at hU with h
  · rw [List.mem_singleton] at hU
    subst hU
    exact (C.coefficient x.1 (x.2.terminalExponent h)).domain_open.mem_nhds
      (C.coefficient x.1 (x.2.terminalExponent h)).contains_germ
  · simp at hU

/-- The window domains of a transition are coefficient domains, hence neighbourhoods of the germ
point. Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,101–158. -/
private theorem baseWindowDomain_nhds (C : PacketCore Tag F n b) (t : TransitionRequest m)
    (U : Set (ComplexSpace n)) (hU : U ∈ PacketRequest.transitionWindowDomains C t) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  unfold PacketRequest.transitionWindowDomains at hU
  split_ifs at hU with h
  · obtain ⟨sign, α, hα, a, -, -, rfl⟩ := h.mem_toFinset.mp (Finset.mem_toList.mp hU)
    exact (C.coefficient sign (α.terminalExponent hα)).domain_open.mem_nhds
      (C.coefficient sign (α.terminalExponent hα)).contains_germ
  · simp at hU

/-- Every set of the base lists of an item is a neighbourhood of the germ point.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127. -/
theorem ItemDomainLists.base_nhds (C : PacketCore Tag F n b) (X : ItemDomainLists m n b) :
    (∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)),
      U ∈ X.baseTransition C t → U ∈ 𝓝 (fun j => (b j : ℂ))) ∧
    (∀ (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)),
      U ∈ X.baseLabel C x → U ∈ 𝓝 (fun j => (b j : ℂ))) ∧
    (∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ X.baseUse C u → U ∈ 𝓝 (fun j => (b j : ℂ))) := by
  refine ⟨fun t U hU => ?_, fun x U hU => ?_, fun u U hU => ?_⟩
  · simp only [ItemDomainLists.baseTransition, List.mem_append] at hU
    rcases hU with (hU | hU) | hU
    · exact baseWindowDomain_nhds C t U hU
    · exact C.transitionDomains_nhds t U hU
    · exact X.transition_nhds t U hU
  · simp only [ItemDomainLists.baseLabel, List.mem_append] at hU
    rcases hU with (hU | hU) | hU
    · exact baseTerminalDomain_nhds C x U hU
    · exact C.labelDomains_nhds x U hU
    · exact X.label_nhds x U hU
  · simp only [ItemDomainLists.baseUse, List.mem_append] at hU
    rcases hU with (hU | hU) | hU
    · exact baseTerminalDomain_nhds C (u.sign, u.label) U hU
    · exact C.useDomains_nhds u U hU
    · exact X.use_nhds u U hU

end Hilbert16.Blueprint
