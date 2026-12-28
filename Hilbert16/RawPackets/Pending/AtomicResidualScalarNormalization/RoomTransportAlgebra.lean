import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Pending.ContextPayloadLists
import Hilbert16.FramePolynomial.PreparationDomainPullbacks
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.RoomTransport
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.RoomTransportDef
import Hilbert16.Retest.FormalArray
/-! # Composing guarded room transport

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,245–313.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.ResidualNormalization
open Set Hilbert16.Blueprint Hilbert16.FramePolynomial
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem roomFits_union (O K L : PacketRequest m n k b)
    (hk : OrdinaryRoomFits C O K) (hl : OrdinaryRoomFits C O L) :
    OrdinaryRoomFits C O (OwningSymbols.unionReq K L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα hnew
    rcases hnew with ⟨hx, hn⟩ | ⟨u, hu, hn, hs, ht⟩ | ⟨t, ht, hn, a, ha, hc⟩
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact hk.1 sign α hα (Or.inl ⟨hx, hn⟩)
      · exact hl.1 sign α hα (Or.inl ⟨hx, hn⟩)
    · rcases List.mem_append.mp hu with hu | hu
      · exact hk.1 sign α hα (Or.inr (Or.inl ⟨u, hu, hn, hs, ht⟩))
      · exact hl.1 sign α hα (Or.inr (Or.inl ⟨u, hu, hn, hs, ht⟩))
    · rcases List.mem_append.mp ht with ht | ht
      · exact hk.1 sign α hα (Or.inr (Or.inr ⟨t, ht, hn, a, ha, hc⟩))
      · exact hl.1 sign α hα (Or.inr (Or.inr ⟨t, ht, hn, a, ha, hc⟩))
  · intro U hu hn
    rcases List.mem_append.mp hu with hu | hu
    · exact hk.2.1 U hu hn
    · exact hl.2.1 U hu hn
  · intro U hnew
    rcases hnew with ⟨t, ht, hn, hu⟩ | ⟨x, hx, hn, hu⟩ | ⟨u, ht, hn, hu⟩
    · rcases List.mem_append.mp ht with ht | ht
      · exact hk.2.2 U (Or.inl ⟨t, ht, hn, hu⟩)
      · exact hl.2.2 U (Or.inl ⟨t, ht, hn, hu⟩)
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact hk.2.2 U (Or.inr (Or.inl ⟨x, hx, hn, hu⟩))
      · exact hl.2.2 U (Or.inr (Or.inl ⟨x, hx, hn, hu⟩))
    · rcases List.mem_append.mp ht with ht | ht
      · exact hk.2.2 U (Or.inr (Or.inr ⟨u, ht, hn, hu⟩))
      · exact hl.2.2 U (Or.inr (Or.inr ⟨u, ht, hn, hu⟩))

/-- Full fits pay the intermediate preparation's requirements, while its
fixed domain pullbacks pay the next stage's finite guard lists. -/
theorem RoomTransport.comp
    (f g : PacketRequest m n k b → PacketRequest m n k b)
    (refinesf : ∀ R : PacketRequest m n k b, R.Refines (f R)) (refinesg : ∀ R : PacketRequest m n k b, R.Refines (g R))
    (hf : RoomTransport C f) (hg : RoomTransport C g)
    (hp : PreparationDomainPullbacks C g) : RoomTransport C (fun R => f (g R)) := by
  obtain ⟨Yf, hf⟩ := hf
  obtain ⟨Yg, hg⟩ := hg
  obtain ⟨Yfg, hp⟩ := hp Yf
  obtain ⟨Y, _, _, _, hleft, hright⟩ := frameContextPayloadLists_exists C C Yg Yfg
  refine ⟨Y, ?_⟩
  intro K L O hold hroom hreq hpay
  have hG := hg K L O ((refinesf (g K)).trans hold) hroom hreq
    (fun U hu => hpay U (hleft K L U hu))
  have hsmall : (g L).ordinary.smaller = L.ordinary.smaller :=
    Subset.antisymm (refines_smaller (refinesg L)) hG.1
  have hlarge : (g L).ordinary.larger = L.ordinary.larger :=
    Subset.antisymm (refines_larger (refinesg L)) hG.2.1
  have hF := hf (g K) (g L) O hold
    ⟨hroom.1.trans hsmall.symm, hroom.2.trans hlarge.symm⟩ hG.2.2.2.1
    (fun U hu => hpay U (hright K L U (hp K L U hu)))
  exact ⟨hG.1.trans hF.1, hG.2.1.trans hF.2.1, hF.2.2⟩

/-- Both literal branches retain the same later input boxes. -/
theorem RoomTransport.union
    (f g : PacketRequest m n k b → PacketRequest m n k b)
    (hf : RoomTransport C f) (hg : RoomTransport C g) :
    RoomTransport C (fun R => OwningSymbols.unionReq (f R) (g R)) := by
  obtain ⟨Yf, hf⟩ := hf
  obtain ⟨Yg, hg⟩ := hg
  obtain ⟨Y, _, _, _, hleft, hright⟩ := frameContextPayloadLists_exists C C Yf Yg
  refine ⟨Y, ?_⟩
  intro K L O hold hroom hreq hpay
  have hF := hf K L O ((OwningSymbols.unionReq_refines_left _ _).trans hold)
    hroom hreq (fun U hu => hpay U (hleft K L U hu))
  have hG := hg K L O ((OwningSymbols.unionReq_refines_right _ _).trans hold)
    hroom hreq (fun U hu => hpay U (hright K L U hu))
  exact ⟨fun z hz => ⟨hF.1 hz, hG.1 hz⟩,
    fun z hz => ⟨hF.2.1 hz, hG.2.1 hz⟩, roomFits_union O _ _ hF.2.2 hG.2.2⟩

end Hilbert16.RawPackets.ResidualNormalization
