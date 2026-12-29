import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.FramePolynomial.ContextBaseGuardCore
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Hilbert16.Blueprint Hilbert16.PacketCalculus
  Hilbert16.OrdinaryPacketPackages
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/- A new base domain belongs to one original transition, label or use list.
Its fixed guard is appended by the decorator. Supply that concrete new
item to the existing fit; the overlay retains the original input keys.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–109. -/
/-- A fit of the decorated core pays the fixed guard of each new base domain. -/
theorem frameContextBaseGuardCore_newBaseFit (C : PacketCore Tag F n b)
    (X : ItemDomainLists m n b) (K L O : PacketRequest m n k b)
    (hfit : OrdinaryRoomFits (frameContextBaseGuardCore C X) (K.overlay O) L)
    (U : Set (ComplexSpace n))
    (hnew : PacketRequest.NewBaseItemDomain C X K L U) :
    closure O.ordinary.larger ⊆ frameContextDomainGuard b U := by
  have hitem : PacketRequest.NewItemDomain (frameContextBaseGuardCore C X) (K.overlay O) L
      (frameContextDomainGuard b U) := by
    rcases hnew with ⟨t, htL, htK, hU⟩ | ⟨x, hxL, hxK, hU⟩ | ⟨u, huL, huK, hU⟩
    · exact Or.inl ⟨t, htL, htK, List.mem_append_right _ (List.mem_map.mpr ⟨U, hU, rfl⟩)⟩
    · exact Or.inr (Or.inl ⟨x, hxL, hxK, List.mem_append_right _ (List.mem_map.mpr ⟨U, hU, rfl⟩)⟩)
    · exact Or.inr (Or.inr ⟨u, huL, huK, List.mem_append_right _ (List.mem_map.mpr ⟨U, hU, rfl⟩)⟩)
  exact hfit.2.2 (frameContextDomainGuard b U) hitem

end Hilbert16.FramePolynomial
