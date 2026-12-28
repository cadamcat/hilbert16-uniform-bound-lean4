import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanNewItemDomains
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanTwoCallUses
import Hilbert16.RawPackets.Pending.SourcePlanNewTerminalDomain
import Hilbert16.Retest.FormalArray
/-! # Domains of two canonical source plans -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Each base list of the empty assignment is a prefix of the same list for any
assignment, so a domain paid with no extra lists stays paid after those lists
are attached. -/
private theorem newBaseItemDomain_of_empty (C : PacketCore Tag F n b)
    (X : ItemDomainLists m n b) {K L : PacketRequest m n k b}
    {U : Set (ComplexSpace n)}
    (h : PacketRequest.NewBaseItemDomain C ItemDomainLists.empty K L U) :
    PacketRequest.NewBaseItemDomain C X K L U := by
  unfold PacketRequest.NewBaseItemDomain at h ⊢
  rcases h with ⟨t, htL, htK, hU⟩ | ⟨x, hxL, hxK, hU⟩ | ⟨u, huL, huK, hU⟩
  · refine Or.inl ⟨t, htL, htK, ?_⟩
    rw [ItemDomainLists.baseTransition] at hU ⊢
    unfold ItemDomainLists.empty at hU
    dsimp only at hU
    rw [List.append_nil] at hU
    exact List.mem_append_left (X.transition t) hU
  · refine Or.inr (Or.inl ⟨x, hxL, hxK, ?_⟩)
    rw [ItemDomainLists.baseLabel] at hU ⊢
    unfold ItemDomainLists.empty at hU
    dsimp only at hU
    rw [List.append_nil] at hU
    exact List.mem_append_left (X.label x) hU
  · refine Or.inr (Or.inr ⟨u, huL, huK, ?_⟩)
    rw [ItemDomainLists.baseUse] at hU ⊢
    unfold ItemDomainLists.empty at hU
    dsimp only at hU
    rw [List.append_nil] at hU
    exact List.mem_append_left (X.use u) hU

/- Choose the finite lists supplied by initialSourcePlan_newItemDomains_exists
before either request. Lift the terminal-domain conclusion from empty lists
by the left parts of baseTransition, baseLabel and baseUse. The source plan
keeps the original requirements, so the extra-requirement case is impossible.
The item-domain clause is the chosen list witness's two-call implication.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,101–158. -/
/-- One fixed list assignment pays all three domain classes newly used by
two canonical initial source plans. No room-containment law is asserted.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,101–158. -/
theorem initialSourcePlan_twoCallDomains_exists (C : PacketCore Tag F n b) :
    let domains := fun y : PacketDomainUse m =>
      C.labelDomains (y.sign, y.label) ++ C.useDomains y
    let labelList := fun x : Bool × PacketLabel m =>
      (sourceLabelBandUses x).flatMap domains
    let useList := fun u : PacketDomainUse m =>
      [u].flatMap domains
    let transitionList := fun t : TransitionRequest m =>
      (sourceMainUses C t ++ sourceBackgroundUses C t).flatMap domains
    ∃ X : ItemDomainLists m n b,
      X.label = labelList ∧
      X.use = useList ∧
      X.transition = transitionList ∧
      ∀ K L : PacketRequest m n k b,
        (∀ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m),
          PacketRequest.NewLabel C
            (buildInitialSourcePlan C K).working
            (buildInitialSourcePlan C L).working sign α →
          PacketRequest.NewBaseItemDomain C X K L
            (C.coefficient sign (α.terminalExponent hα)).domain) ∧
        (∀ U ∈ (buildInitialSourcePlan C L).working.ordinaryDomainRequirements,
          U ∉ (buildInitialSourcePlan C K).working.ordinaryDomainRequirements →
          U ∉ L.ordinaryDomainRequirements →
          PacketRequest.NewBaseItemDomain C X K L U) ∧
        (∀ U : Set (ComplexSpace n),
          PacketRequest.NewItemDomain C
            (buildInitialSourcePlan C K).working
            (buildInitialSourcePlan C L).working U →
          PacketRequest.NewBaseItemDomain C X K L U) := by
  intro domains labelList useList transitionList
  have hpack := initialSourcePlan_newItemDomains_exists C
  dsimp only at hpack
  obtain ⟨X, hlabel, huse, htrans, hitem⟩ := hpack
  refine ⟨X, hlabel, huse, htrans, ?_⟩
  intro K L
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα hnew
    exact newBaseItemDomain_of_empty C X
      (Hilbert16.RawPackets.sourcePlan_newTerminalDomain C K L sign α hα hnew)
  · intro U hmem _ hnot
    rw [buildInitialSourcePlan_requirements C L] at hmem
    exact absurd hmem hnot
  · intro U hU
    exact hitem K L U hU

#print axioms initialSourcePlan_twoCallDomains_exists

end Hilbert16.OrdinaryPacketPackages
