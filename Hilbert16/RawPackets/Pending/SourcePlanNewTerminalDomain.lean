import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.TransitionWindowDomainsFinite
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanUseCases
import Hilbert16.Retest.FormalArray
/-! # New terminal domains of canonical source plans

The finite children of a retained transition are the same in both source
plans. A new terminal coefficient domain therefore belongs to an item that
was already new in the original requests.
Source: `03-separation.tex:91–112`; `04-calculus.tex:101–158`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A terminal coefficient domain lies in the base list of its label pair. -/
private theorem mem_baseLabel_of_terminal (C : PacketCore Tag F n b)
    (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m) :
    (C.coefficient sign (α.terminalExponent hα)).domain ∈
      ItemDomainLists.empty.baseLabel C (sign, α) := by
  unfold ItemDomainLists.baseLabel PacketRequest.labelTerminalDomains
  rw [dite_eq_left hα]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))

/-- A terminal coefficient domain lies in the base list of a use of that label. -/
private theorem mem_baseUse_of_terminal (C : PacketCore Tag F n b)
    (u : PacketDomainUse m) (hα : u.label.1 = Fin.last m) :
    (C.coefficient u.sign (u.label.terminalExponent hα)).domain ∈
      ItemDomainLists.empty.baseUse C u := by
  unfold ItemDomainLists.baseUse PacketRequest.labelTerminalDomains
  rw [dite_eq_left hα]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))

/-- A window child below the budget contributes its terminal coefficient domain to the
transition's window list. -/
private theorem mem_transitionWindowDomains (C : PacketCore Tag F n b)
    (t : TransitionRequest m) (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m)
    (a : ℝ) (ha : a < max 0 t.budget + 1)
    (hcase : (t.sign = sign ∧ a ∈ C.tree.children sign t.band t.prefixValues ∧
        α = PacketLabel.child t.band t.prefixValues a) ∨
      ∃ j l : Fin m, a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∧
        α = PacketLabel.child j 0 a) :
    (C.coefficient sign (α.terminalExponent hα)).domain ∈
      PacketRequest.transitionWindowDomains C t := by
  unfold PacketRequest.transitionWindowDomains
  classical
  rw [dite_eq_left (PacketRequest.transitionWindowDomains_finite C t), Finset.mem_toList,
    Set.Finite.mem_toFinset]
  exact ⟨sign, α, hα, a, ha, hcase, rfl⟩

/-- The window list is the first part of the empty base list of a transition. -/
private theorem mem_baseTransition_of_window (C : PacketCore Tag F n b)
    (t : TransitionRequest m) {U : Set (ComplexSpace n)}
    (hU : U ∈ PacketRequest.transitionWindowDomains C t) :
    U ∈ ItemDomainLists.empty.baseTransition C t :=
  List.mem_append_left _ (List.mem_append_left _ hU)

/-- A terminal domain use present in the later source plan and absent from the earlier one is
paid by an original use of the later request, or by a transition the later request adds. -/
private theorem sourcePlan_newTerminalDomain_of_domainUse (C : PacketCore Tag F n b)
    (K L : PacketRequest m n k b) (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m)
    (u : PacketDomainUse m)
    (huL : u ∈ (buildInitialSourcePlan C L).working.domainUses)
    (huK : u ∉ (buildInitialSourcePlan C K).working.domainUses)
    (husign : u.sign = sign) (hulabel : u.label = α) :
    PacketRequest.NewBaseItemDomain C ItemDomainLists.empty K L
      (C.coefficient sign (α.terminalExponent hα)).domain := by
  subst husign
  subst hulabel
  unfold PacketRequest.NewBaseItemDomain
  rcases terminalSourceUse_cases C L huL hα with asked | zero | ⟨t, ht, a, ha, rfl⟩ |
    ⟨t, ht, l, sign, j, matchAt, a, ha, rfl⟩
  · have fresh : u ∉ K.domainUses := fun old => huK ((buildInitialSourcePlan C K).refines.2.2.2.1 u old)
    exact Or.inr (Or.inr ⟨u, asked, fresh, mem_baseUse_of_terminal C u hα⟩)
  · have fixed : u ∈ fixedZeroUses C := List.mem_append_right _ zero
    exact (huK (buildInitialSourcePlan_fixedZeroUse C K fixed)).elim
  · have terms := ((sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget).exact_terms a).mp ha
    have fresh : t ∉ K.transitions := fun old => huK ((buildInitialSourcePlan C K).child_use t old a ha)
    exact Or.inl ⟨t, ht, fresh, mem_baseTransition_of_window C t
      (mem_transitionWindowDomains C t t.sign (PacketLabel.child t.band t.prefixValues a) hα a terms.2
        (Or.inl ⟨rfl, terms.1, rfl⟩))⟩
  · have terms := ((sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).exact_terms a).mp ha
    have fresh : t ∉ K.transitions := fun old =>
      huK ((buildInitialSourcePlan C K).background_child_use l sign j t old matchAt a ha)
    exact Or.inl ⟨t, ht, fresh, mem_baseTransition_of_window C t
      (mem_transitionWindowDomains C t sign (PacketLabel.child j 0 a) hα a terms.2
        (Or.inr ⟨j, l, terms.1, rfl⟩))⟩

/- Expand NewLabel and the actual canonical working labels and domain uses.
Each retained transition has the identical main/background child list at
max 0 budget + 1, so membership in the earlier plan excludes that case.
Zero-prefix labels, parents and own-band copies are nonterminal. Original
new labels/uses pay their base lists; new transitions pay their finite
transitionWindowDomains, using transitionWindowDomains_finite. -/
/-- A terminal coefficient domain newly used by the canonical source plan is
paid by a new item of the original requests, with no extra domain lists.
Source: `03-separation.tex:91–112`; `04-calculus.tex:101–158`. -/
theorem sourcePlan_newTerminalDomain (C : PacketCore Tag F n b)
    (K L : PacketRequest m n k b) (sign : Bool) (α : PacketLabel m)
    (hα : α.1 = Fin.last m)
    (hnew : PacketRequest.NewLabel C
      (buildInitialSourcePlan C K).working
      (buildInitialSourcePlan C L).working sign α) :
    PacketRequest.NewBaseItemDomain C ItemDomainLists.empty K L
      (C.coefficient sign (α.terminalExponent hα)).domain := by
  unfold PacketRequest.NewLabel at hnew
  unfold PacketRequest.NewBaseItemDomain
  rcases hnew with ⟨hlL, hlK⟩ | ⟨u, huL, huK, husign, hulabel⟩ | ⟨t, htL, htK, a, ha, hcase⟩
  · have listed := buildInitialSourcePlan_terminalLabel_iff C L (x := (sign, α)) hα
    exact Or.inr (Or.inl ⟨(sign, α), listed.mp hlL,
      fun old => hlK ((buildInitialSourcePlan C K).refines.1 old),
      mem_baseLabel_of_terminal C sign α hα⟩)
  · exact sourcePlan_newTerminalDomain_of_domainUse C K L sign α hα u huL huK husign hulabel
  · rw [buildInitialSourcePlan_transitions] at htL htK
    left
    refine ⟨t, htL, htK, mem_baseTransition_of_window C t ?_⟩
    exact mem_transitionWindowDomains C t sign α hα a ha hcase

#print axioms sourcePlan_newTerminalDomain

end Hilbert16.RawPackets
