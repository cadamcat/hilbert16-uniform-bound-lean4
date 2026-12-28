import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NewItemDomainAnti
import Hilbert16.Blueprint.Pending.NewLabelAnti
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Pending.ContextPayloadLists
import Hilbert16.FramePolynomial.Pending.NativeFiniteMonomialLibraryEndpointRooms.FitTools
import Hilbert16.FramePolynomial.PreparationDomainPullbacks
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.RoomTransportDef
import Hilbert16.Retest.FormalArray
/-! # Room transport with finite domain guards

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,245–313.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.ResidualNormalization
open Set Hilbert16.Blueprint Hilbert16.FramePolynomial
open Hilbert16.FramePolynomial.NativeFiniteRooms
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem newBase_union_right (C : PacketCore Tag F n b)
    (Y : ItemDomainLists m n b) (K L : PacketRequest m n k b)
    (U : Set (ComplexSpace n))
    (h : PacketRequest.NewBaseItemDomain C Y K (OwningSymbols.unionReq K L) U) :
    PacketRequest.NewBaseItemDomain C Y K L U := by
  rcases h with ⟨t, ht, hn, hu⟩ | ⟨x, hx, hn, hu⟩ | ⟨u, ht, hn, hu⟩
  · rcases List.mem_append.mp ht with ht | ht
    · exact False.elim (hn ht)
    · exact Or.inl ⟨t, ht, hn, hu⟩
  · rcases Finset.mem_union.mp hx with hx | hx
    · exact False.elim (hn hx)
    · exact Or.inr (Or.inl ⟨x, hx, hn, hu⟩)
  · rcases List.mem_append.mp ht with ht | ht
    · exact False.elim (hn ht)
    · exact Or.inr (Or.inr ⟨u, ht, hn, hu⟩)

theorem roomFits_mono_right (C : PacketCore Tag F n b)
    (O K L : PacketRequest m n k b) (hKL : K.Refines L)
    (hfit : OrdinaryRoomFits C O L) : OrdinaryRoomFits C O K := by
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα hnew
    apply hfit.1 sign α hα
    rcases hnew with ⟨hl, hn⟩ | ⟨u, hu, hn, hs, hl⟩ | ⟨t, ht, hn, a, ha, hc⟩
    · exact Or.inl ⟨hKL.1 hl, hn⟩
    · exact Or.inr (Or.inl ⟨u, refines_uses hKL u hu, hn, hs, hl⟩)
    · exact Or.inr (Or.inr ⟨t, refines_transitions hKL t ht, hn, a, ha, hc⟩)
  · intro U hu hn
    exact hfit.2.1 U (refines_requirements hKL U hu) hn
  · intro U hnew
    apply hfit.2.2 U
    rcases hnew with ⟨t, ht, hn, hu⟩ | ⟨x, hx, hn, hu⟩ | ⟨u, ht, hn, hu⟩
    · exact Or.inl ⟨t, refines_transitions hKL t ht, hn, hu⟩
    · exact Or.inr (Or.inl ⟨x, hKL.1 hx, hn, hu⟩)
    · exact Or.inr (Or.inr ⟨u, refines_uses hKL u ht, hn, hu⟩)

/-- A full prepared map supplies guarded transport for its actual stored
preparation. No equality with another chosen map is required. -/
theorem roomTransport_map (C P Q : PacketCore Tag F n b)
    (M : PreparedPacketEvaluationMap P Q)
    (hp : PreparationDomainPullbacks C M.prepare) : RoomTransport C M.prepare := by
  obtain ⟨Yq, _, _, _, _, hy⟩ :=
    frameContextPayloadLists_exists Q C ItemDomainLists.empty ItemDomainLists.empty
  obtain ⟨Yp, hp⟩ := hp ItemDomainLists.empty
  obtain ⟨Y, _, _, _, hleft, hright⟩ := frameContextPayloadLists_exists C C Yq Yp
  refine ⟨Y, ?_⟩
  intro K L O hold hroom hreq hpay
  let J := OwningSymbols.unionReq K L
  have hKJ : K.Refines J := OwningSymbols.unionReq_refines_left _ _
  have hLJ : L.Refines J := OwningSymbols.unionReq_refines_right _ _
  have hKO : K.Refines O := (M.refines K).trans hold
  have hf : OrdinaryRoomFits Q (K.overlay O) J := by
    refine ⟨?_, ?_, ?_⟩
    · intro sign α hα hnew
      exact hpay _ (hleft K L _ (hy K L _ (newBase_union_right Q ItemDomainLists.empty K L _
        (label_base Q sign α hα hnew))))
    · intro U hu hn
      rcases List.mem_append.mp hu with hu | hu
      · exact False.elim (hn (refines_requirements hKO U hu))
      · exact hreq U hu hn
    · intro U hnew
      exact hpay U (hleft K L U (hy K L U (newBase_union_right Q ItemDomainLists.empty K L U
        (item_base Q hnew))))
  have hsmall : O.ordinary.smaller ⊆ J.ordinary.smaller := by
    intro z hz
    exact ⟨(refines_smaller hKO) hz, by simpa only [hroom.1] using hz⟩
  have hlarge : O.ordinary.larger ⊆ J.ordinary.larger := by
    intro z hz
    exact ⟨(refines_larger hKO) hz, by simpa only [hroom.2] using hz⟩
  have hkept := M.prepare_keepsIn K J O hKJ hsmall hlarge hf hold
  have hmono := M.prepare_roomFit.prepare_refines L J hLJ
  have hfit := M.prepare_roomFit.prepare_roomFits K J O hKJ hf hold
  have hfitP := roomFits_mono_right P O _ _ hmono hfit
  refine ⟨?_, ?_, ?_, hfitP.2.1, ?_⟩
  · rw [← hroom.1]
    exact hkept.1.trans (refines_smaller hmono)
  · rw [← hroom.2]
    exact hkept.2.trans (refines_larger hmono)

  · intro sign α hα hnew
    exact hpay _ (hright K L _ (hp K L _ (label_base C sign α hα
      (PacketRequest.NewLabel_anti C hold hnew))))
  · intro U hnew
    exact hpay U (hright K L U (hp K L U (item_base C
      (PacketRequest.NewItemDomain_anti C hold hnew))))

end Hilbert16.RawPackets.ResidualNormalization
