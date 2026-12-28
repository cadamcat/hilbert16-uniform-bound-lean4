import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Room transport with finite domain guards

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,245–313.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.ResidualNormalization
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem refines_smaller {K L : PacketRequest m n k b} (h : K.Refines L) :
    L.ordinary.smaller ⊆ K.ordinary.smaller := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, hs, _, _⟩
  exact hs

theorem refines_larger {K L : PacketRequest m n k b} (h : K.Refines L) :
    L.ordinary.larger ⊆ K.ordinary.larger := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hl, _⟩
  exact hl

theorem refines_requirements {K L : PacketRequest m n k b} (h : K.Refines L) :
    ∀ U ∈ K.ordinaryDomainRequirements, U ∈ L.ordinaryDomainRequirements := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hr⟩
  exact hr

theorem refines_uses {K L : PacketRequest m n k b} (h : K.Refines L) :
    ∀ u ∈ K.domainUses, u ∈ L.domainUses := by
  rcases h with ⟨_, _, _, hu, _⟩
  exact hu

theorem refines_transitions {K L : PacketRequest m n k b} (h : K.Refines L) :
    ∀ t ∈ K.transitions, t ∈ L.transitions := by
  rcases h with ⟨_, _, _, _, _, _, ht, _⟩
  exact ht

/-- A fixed guard list transports both later boxes and the complete source
fit. Explicit requirements are paid separately on the actual later room. -/
def RoomTransport (C : PacketCore Tag F n b)
    (f : PacketRequest m n k b → PacketRequest m n k b) : Prop :=
  ∃ Y : ItemDomainLists m n b,
    ∀ K L O : PacketRequest m n k b,
      (f K).Refines O →
      (O.ordinary.smaller = L.ordinary.smaller ∧ O.ordinary.larger = L.ordinary.larger) →
      (∀ U ∈ L.ordinaryDomainRequirements, U ∉ O.ordinaryDomainRequirements →
        closure O.ordinary.larger ⊆ U) →
      (∀ U, PacketRequest.NewBaseItemDomain C Y K L U →
        closure O.ordinary.larger ⊆ U) →
      L.ordinary.smaller ⊆ (f L).ordinary.smaller ∧
        L.ordinary.larger ⊆ (f L).ordinary.larger ∧ OrdinaryRoomFits C O (f L)

end Hilbert16.RawPackets.ResidualNormalization
