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
import Hilbert16.Blueprint.Pending.TransitionWindowDomainsFinite
import Hilbert16.Blueprint.Systems
import Hilbert16.FrameMaps.FiniteMapDomainPreparation
import Hilbert16.IndependentDerivatives.Pending.BaseItemBudget
import Hilbert16.IndependentDerivatives.Pending.BaseItemNhds
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.RawPackets.Pending.AtomicResidualPacketData.FitWeakening
import Hilbert16.Retest.FormalArray
/-! # Fixed guards for ordinary rooms of retained evaluation maps

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AtomicResidualPacketData
open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private def mappedDomainLists (Q : PacketCore Tag F n b) : ItemDomainLists m n b where
  transition := ItemDomainLists.empty.baseTransition Q
  label := ItemDomainLists.empty.baseLabel Q
  use := ItemDomainLists.empty.baseUse Q
  transition_nhds := (ItemDomainLists.empty.base_nhds Q).1
  label_nhds := (ItemDomainLists.empty.base_nhds Q).2.1
  use_nhds := (ItemDomainLists.empty.base_nhds Q).2.2
  transition_budget := ItemDomainLists.empty.baseTransition_budget Q
  transition_open := ItemDomainLists.empty.baseTransition_open Q
  label_open := ItemDomainLists.empty.baseLabel_open Q
  use_open := ItemDomainLists.empty.baseUse_open Q

private theorem mappedDomainLists_capture (C Q : PacketCore Tag F n b)
    {K L : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    (h : PacketRequest.NewBaseItemDomain Q ItemDomainLists.empty K L U) :
    PacketRequest.NewBaseItemDomain C (mappedDomainLists Q) K L U := by
  rcases h with ⟨t, ht, hn, hU⟩ | ⟨x, hx, hn, hU⟩ | ⟨u, hu, hn, hU⟩
  · exact Or.inl ⟨t, ht, hn, List.mem_append_right _ hU⟩
  · exact Or.inr (Or.inl ⟨x, hx, hn, List.mem_append_right _ hU⟩)
  · exact Or.inr (Or.inr ⟨u, hu, hn, List.mem_append_right _ hU⟩)

private theorem mappedLabel_base (Q : PacketCore Tag F n b)
    {K L : PacketRequest m n k b} (sign : Bool) (α : PacketLabel m)
    (hα : α.1 = Fin.last m) (h : PacketRequest.NewLabel Q K L sign α) :
    PacketRequest.NewBaseItemDomain Q ItemDomainLists.empty K L
      (Q.coefficient sign (α.terminalExponent hα)).domain := by
  classical
  have hlabel : (Q.coefficient sign (α.terminalExponent hα)).domain ∈
      PacketRequest.labelTerminalDomains Q (sign, α) := by
    rw [PacketRequest.labelTerminalDomains, dite_eq_left hα]
    exact List.mem_singleton.mpr rfl
  rcases h with ⟨hl, hn⟩ | ⟨u, hu, hn, hs, hl⟩ | ⟨t, ht, hn, a, ha, hc⟩
  · exact Or.inr (Or.inl ⟨(sign, α), hl, hn,
      List.mem_append_left _ (List.mem_append_left _ hlabel)⟩)
  · refine Or.inr (Or.inr ⟨u, hu, hn, List.mem_append_left _ (List.mem_append_left _ ?_)⟩)
    simpa only [hs, hl] using hlabel
  · refine Or.inl ⟨t, ht, hn, List.mem_append_left _ (List.mem_append_left _ ?_)⟩
    rw [PacketRequest.transitionWindowDomains,
      dite_eq_left (PacketRequest.transitionWindowDomains_finite Q t), Finset.mem_toList,
      Set.Finite.mem_toFinset]
    exact ⟨sign, α, hα, a, ha, hc, rfl⟩

private theorem mappedItem_base (Q : PacketCore Tag F n b)
    {K L : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    (h : PacketRequest.NewItemDomain Q K L U) :
    PacketRequest.NewBaseItemDomain Q ItemDomainLists.empty K L U := by
  rcases h with ⟨t, ht, hn, hU⟩ | ⟨x, hx, hn, hU⟩ | ⟨u, hu, hn, hU⟩
  · exact Or.inl ⟨t, ht, hn, List.mem_append_left _ (List.mem_append_right _ hU)⟩
  · exact Or.inr (Or.inl ⟨x, hx, hn, List.mem_append_left _ (List.mem_append_right _ hU)⟩)
  · exact Or.inr (Or.inr ⟨u, hu, hn, List.mem_append_left _ (List.mem_append_right _ hU)⟩)

private theorem mappedUnion_new (Q : PacketCore Tag F n b)
    {K L : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    (h : PacketRequest.NewBaseItemDomain Q ItemDomainLists.empty K
      (Hilbert16.OwningSymbols.unionReq K L) U) :
    PacketRequest.NewBaseItemDomain Q ItemDomainLists.empty K L U := by
  rcases h with ⟨t, ht, hn, hU⟩ | ⟨x, hx, hn, hU⟩ | ⟨u, hu, hn, hU⟩
  · rcases List.mem_append.mp ht with ht | ht
    · exact (hn ht).elim
    · exact Or.inl ⟨t, ht, hn, hU⟩
  · rcases Finset.mem_union.mp hx with hx | hx
    · exact (hn hx).elim
    · exact Or.inr (Or.inl ⟨x, hx, hn, hU⟩)
  · rcases List.mem_append.mp hu with hu | hu
    · exact (hn hu).elim
    · exact Or.inr (Or.inr ⟨u, hu, hn, hU⟩)

/-- The map transfers new explicit requirements without identifying the
two input requests. Their union pays its new items from the same fixed
guards; monotonicity then recovers the original later prepared request.
Both boxes of the auxiliary test room are retained when they lie in the
later input room.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127. -/
theorem preparedMapGuardedSourceFit_exists (C P Q : PacketCore Tag F n b)
    (M : PreparedPacketEvaluationMap P Q) :
    ∃ Y : ItemDomainLists m n b,
      ∀ K L O : PacketRequest m n k b, (M.prepare K).Refines O →
        (∀ U ∈ L.ordinaryDomainRequirements, U ∉ O.ordinaryDomainRequirements →
          closure O.ordinary.larger ⊆ U) →
        (∀ U : Set (ComplexSpace n), PacketRequest.NewBaseItemDomain C Y K L U →
          closure O.ordinary.larger ⊆ U) →
        OrdinaryRoomFits P O (M.prepare L) ∧
        (O.ordinary.smaller ⊆ L.ordinary.smaller →
          O.ordinary.larger ⊆ L.ordinary.larger →
          O.ordinary.smaller ⊆ (M.prepare L).ordinary.smaller ∧
            O.ordinary.larger ⊆ (M.prepare L).ordinary.larger) := by
  refine ⟨mappedDomainLists Q, ?_⟩
  intro K L O hMO hrequirements hpay
  let J := Hilbert16.OwningSymbols.unionReq K L
  have hKO := (M.refines K).trans hMO
  rcases hKO with ⟨_, _, _, _, _, _, _, _, _, _, _, hOsK, hOlK, hreqKO⟩
  have hfitQ : OrdinaryRoomFits Q (K.overlay O) J := by
    refine ⟨?_, ?_, ?_⟩
    · intro sign α hα hnew
      exact hpay _ (mappedDomainLists_capture C Q
        (mappedUnion_new Q (mappedLabel_base Q sign α hα hnew)))
    · intro U hU hnot
      change U ∈ K.ordinaryDomainRequirements ++ L.ordinaryDomainRequirements at hU
      rcases List.mem_append.mp hU with hU | hU
      · exact (hnot (hreqKO U hU)).elim
      · exact hrequirements U hU hnot
    · intro U hnew
      exact hpay U (mappedDomainLists_capture C Q
        (mappedUnion_new Q (mappedItem_base Q hnew)))
  have hKJ := Hilbert16.OwningSymbols.unionReq_refines_left K L
  have hprepared := M.prepare_roomFit.prepare_roomFits K J O hKJ hfitQ hMO
  have hLJ := M.prepare_roomFit.prepare_refines L J
    (Hilbert16.OwningSymbols.unionReq_refines_right K L)
  refine ⟨ordinaryRoomFits_target_of_refines P hLJ hprepared, ?_⟩
  intro hs hl
  have hretained := M.prepare_keepsIn K J O hKJ
    (fun z hz => ⟨hOsK hz, hs hz⟩) (fun z hz => ⟨hOlK hz, hl hz⟩) hfitQ hMO
  rcases hLJ with ⟨_, _, _, _, _, _, _, _, _, _, _, hJs, hJl, _⟩
  exact ⟨hretained.1.trans hJs, hretained.2.trans hJl⟩

/-- A retained map's own room law gives fixed guards on any common core.
The two later boxes lie in the earlier prepared boxes. Apply the map law to
the union of the requests, retaining new explicit requirements in the auxiliary
test request, then use preparation monotonicity to recover the later request.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127. -/
theorem preparedMapGuardedRooms_exists (C P Q : PacketCore Tag F n b)
    (M : PreparedPacketEvaluationMap P Q) :
    ∃ Y : ItemDomainLists m n b,
      ∀ K L : PacketRequest m n k b,
        L.ordinary.smaller ⊆ (M.prepare K).ordinary.smaller →
        L.ordinary.larger ⊆ (M.prepare K).ordinary.larger →
        (∀ U : Set (ComplexSpace n), PacketRequest.NewBaseItemDomain C Y K L U →
          closure L.ordinary.larger ⊆ U) →
        L.ordinary.smaller ⊆ (M.prepare L).ordinary.smaller ∧
          L.ordinary.larger ⊆ (M.prepare L).ordinary.larger := by
  refine ⟨mappedDomainLists Q, ?_⟩
  intro K L hs hl hpay
  let J := Hilbert16.OwningSymbols.unionReq K L
  let O : PacketRequest m n k b := {
    (M.prepare K).withRoom L.ordinary with
    ordinaryDomainRequirements := (M.prepare K).ordinaryDomainRequirements ++
      J.ordinaryDomainRequirements }
  have hMO : (M.prepare K).Refines O :=
    ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_rfl,
      fun _ => le_rfl, fun _ h => h, Subset.rfl, le_rfl, le_rfl, le_rfl,
      hs, hl, fun _ h => List.mem_append_left _ h⟩
  have hfit : OrdinaryRoomFits Q (K.overlay O) J := by
    refine ⟨?_, ?_, ?_⟩
    · intro sign α hα hnew
      exact hpay _ (mappedDomainLists_capture C Q
        (mappedUnion_new Q (mappedLabel_base Q sign α hα hnew)))
    · intro U hU hnot
      exact (hnot (List.mem_append_right _ hU)).elim
    · intro U hnew
      exact hpay U (mappedDomainLists_capture C Q
        (mappedUnion_new Q (mappedItem_base Q hnew)))
  rcases M.refines K with ⟨_, _, _, _, _, _, _, _, _, _, _, hKs, hKl, _⟩
  have hretained := M.prepare_keepsIn K J O
    (Hilbert16.OwningSymbols.unionReq_refines_left K L)
    (fun z hz => ⟨hKs (hs hz), hz⟩) (fun z hz => ⟨hKl (hl hz), hz⟩) hfit hMO
  have hJL := M.prepare_roomFit.prepare_refines L J
    (Hilbert16.OwningSymbols.unionReq_refines_right K L)
  rcases hJL with ⟨_, _, _, _, _, _, _, _, _, _, _, hJs, hJl, _⟩
  exact ⟨hretained.1.trans hJs, hretained.2.trans hJl⟩

end Hilbert16.RawPackets.AtomicResidualPacketData
