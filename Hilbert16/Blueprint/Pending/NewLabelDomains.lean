import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.TransitionWindowDomainsFinite
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
/-! # The coefficient domain of a new terminal label is listed for a new item

Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77. -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `rcases h with ⟨hl, hnot⟩ | ⟨u, hu, hnot, hs, hlab⟩ | ⟨t, ht, hnot, a, ha, hcase⟩`.
Label pair: the first disjunct with `x := (sign, α)`; `PacketRequest.labelTerminalDomains`,
`dif_pos hα`, `List.mem_singleton`. Use: the second disjunct with `u`; `subst hs hlab`, the same.
Transition: the third disjunct with `t`; unfold `PacketRequest.transitionWindowDomains`,
`dif_pos (PacketRequest.transitionWindowDomains_finite C t)`, `Finset.mem_toList`,
`Set.Finite.mem_toFinset`, and the witness `⟨sign, α, hα, a, ha, hcase, rfl⟩`. -/
/-- The coefficient domain of a terminal label that `R'` may use beyond `R` is the coefficient
domain of a new label pair, of the label of a new use, or is in the window list of a new
transition.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77. -/
theorem PacketRequest.newLabel_domain_mem (C : PacketCore Tag F n b)
    {R R' : PacketRequest m n k b} {sign : Bool} {α : PacketLabel m} (hα : α.1 = Fin.last m)
    (h : PacketRequest.NewLabel C R R' sign α) :
    (∃ x ∈ R'.labels, x ∉ R.labels ∧ (C.coefficient sign (α.terminalExponent hα)).domain ∈
        PacketRequest.labelTerminalDomains C x) ∨
      (∃ u ∈ R'.domainUses, u ∉ R.domainUses ∧
        (C.coefficient sign (α.terminalExponent hα)).domain ∈
          PacketRequest.labelTerminalDomains C (u.sign, u.label)) ∨
      ∃ t ∈ R'.transitions, t ∉ R.transitions ∧
        (C.coefficient sign (α.terminalExponent hα)).domain ∈
          PacketRequest.transitionWindowDomains C t := by
  rcases h with ⟨hl, hnot⟩ | ⟨u, hu, hnot, hs, hlab⟩ | ⟨t, ht, hnot, a, ha, hcase⟩
  · left
    refine ⟨(sign, α), hl, hnot, ?_⟩
    unfold PacketRequest.labelTerminalDomains
    rw [dite_eq_left hα]
    exact List.mem_singleton.mpr rfl
  · right
    left
    refine ⟨u, hu, hnot, ?_⟩
    rw [hs, hlab]
    unfold PacketRequest.labelTerminalDomains
    rw [dite_eq_left hα]
    exact List.mem_singleton.mpr rfl
  · right
    right
    refine ⟨t, ht, hnot, ?_⟩
    unfold PacketRequest.transitionWindowDomains
    classical
      rw [dite_eq_left (PacketRequest.transitionWindowDomains_finite C t), Finset.mem_toList,
        Set.Finite.mem_toFinset]
    exact ⟨sign, α, hα, a, ha, hcase, rfl⟩

end Hilbert16.Blueprint
