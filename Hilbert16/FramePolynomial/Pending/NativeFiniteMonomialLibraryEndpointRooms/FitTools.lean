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
import Hilbert16.FramePolynomial.Pending.NativeFiniteMonomialLibraryEndpointRooms.DomainPullback
import Hilbert16.Retest.FormalArray
/-! # Full cleared fits from old fits and new domains

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial.NativeFiniteRooms
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem label_base (C : PacketCore Tag F n b) {K L : PacketRequest m n k b}
    (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m)
    (h : PacketRequest.NewLabel C K L sign α) :
    PacketRequest.NewBaseItemDomain C ItemDomainLists.empty K L
      (C.coefficient sign (α.terminalExponent hα)).domain := by
  classical
  have hlabel : (C.coefficient sign (α.terminalExponent hα)).domain ∈
      PacketRequest.labelTerminalDomains C (sign, α) := by
    rw [PacketRequest.labelTerminalDomains, dite_eq_left hα]
    exact List.mem_singleton.mpr rfl
  rcases h with ⟨hl, hn⟩ | ⟨u, hu, hn, hs, hl⟩ | ⟨t, ht, hn, a, ha, hcase⟩
  · exact Or.inr (Or.inl ⟨(sign, α), hl, hn,
      List.mem_append_left _ (List.mem_append_left _ hlabel)⟩)
  · refine Or.inr (Or.inr ⟨u, hu, hn, List.mem_append_left _ (List.mem_append_left _ ?_)⟩)
    simpa only [hs, hl] using hlabel
  · refine Or.inl ⟨t, ht, hn, List.mem_append_left _ (List.mem_append_left _ ?_)⟩
    rw [PacketRequest.transitionWindowDomains,
      dite_eq_left (PacketRequest.transitionWindowDomains_finite C t), Finset.mem_toList,
      Set.Finite.mem_toFinset]
    exact ⟨sign, α, hα, a, ha, hcase, rfl⟩

theorem item_base (C : PacketCore Tag F n b) {K L : PacketRequest m n k b}
    {U : Set (ComplexSpace n)} (h : PacketRequest.NewItemDomain C K L U) :
    PacketRequest.NewBaseItemDomain C ItemDomainLists.empty K L U := by
  rcases h with ⟨t, ht, hn, hU⟩ | ⟨x, hx, hn, hU⟩ | ⟨u, hu, hn, hU⟩
  · exact Or.inl ⟨t, ht, hn, List.mem_append_left _ (List.mem_append_right _ hU)⟩
  · exact Or.inr (Or.inl ⟨x, hx, hn, List.mem_append_left _ (List.mem_append_right _ hU)⟩)
  · exact Or.inr (Or.inr ⟨u, hu, hn, List.mem_append_left _ (List.mem_append_right _ hU)⟩)


/-- An own-room fit pays old items on every subroom; fixed guards pay all
new items of the later output. Explicit requirements remain separate. -/
theorem clearedFit_of_own (C : PacketCore Tag F n b)
    (W₀ W₁ : PacketRequest m n k b) (room : OrdinaryRoom n b)
    (hsub : room.larger ⊆ W₀.ordinary.larger)
    (hown : OrdinaryRoomFits C (PacketRequest.empty W₀.ordinary)
      { W₀ with ordinaryDomainRequirements := [] })
    (hpay : ∀ U : Set (ComplexSpace n),
      PacketRequest.NewBaseItemDomain C ItemDomainLists.empty W₀ W₁ U →
        closure room.larger ⊆ U) :
    OrdinaryRoomFits C (PacketRequest.empty room)
      { W₁ with ordinaryDomainRequirements := [] } := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα hnew
    have oldOrNew : PacketRequest.NewLabel C (PacketRequest.empty W₀.ordinary) W₀ sign α ∨
        PacketRequest.NewLabel C W₀ W₁ sign α := by
      rcases hnew with ⟨hl, _⟩ | ⟨u, hu, _, hs, hl⟩ | ⟨t, ht, _, a, ha, hc⟩
      · by_cases h : (sign, α) ∈ W₀.labels
        · exact Or.inl (Or.inl ⟨h, by simp [PacketRequest.empty]⟩)
        · exact Or.inr (Or.inl ⟨hl, h⟩)
      · by_cases h : u ∈ W₀.domainUses
        · exact Or.inl (Or.inr (Or.inl ⟨u, h, List.not_mem_nil, hs, hl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨u, hu, h, hs, hl⟩))
      · by_cases h : t ∈ W₀.transitions
        · exact Or.inl (Or.inr (Or.inr ⟨t, h, List.not_mem_nil, a, ha, hc⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨t, ht, h, a, ha, hc⟩))
    rcases oldOrNew with hold | hnew
    · exact (closure_mono hsub).trans (hown.1 sign α hα hold)
    · exact hpay _ (label_base C sign α hα hnew)
  · intro U hU _
    exact False.elim (List.not_mem_nil hU)
  · intro U hnew
    have oldOrNew : PacketRequest.NewItemDomain C (PacketRequest.empty W₀.ordinary) W₀ U ∨
        PacketRequest.NewItemDomain C W₀ W₁ U := by
      rcases hnew with ⟨t, ht, _, hU⟩ | ⟨x, hx, _, hU⟩ | ⟨u, hu, _, hU⟩
      · by_cases h : t ∈ W₀.transitions
        · exact Or.inl (Or.inl ⟨t, h, List.not_mem_nil, hU⟩)
        · exact Or.inr (Or.inl ⟨t, ht, h, hU⟩)
      · by_cases h : x ∈ W₀.labels
        · exact Or.inl (Or.inr (Or.inl ⟨x, h, by simp [PacketRequest.empty], hU⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨x, hx, h, hU⟩))
      · by_cases h : u ∈ W₀.domainUses
        · exact Or.inl (Or.inr (Or.inr ⟨u, h, List.not_mem_nil, hU⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨u, hu, h, hU⟩))
    rcases oldOrNew with hold | hnew
    · exact (closure_mono hsub).trans (hown.2.2 U hold)
    · exact hpay U (item_base C hnew)

end Hilbert16.FramePolynomial.NativeFiniteRooms
