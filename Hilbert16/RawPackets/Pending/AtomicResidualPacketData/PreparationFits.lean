import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FrameMaps.FiniteSourcePreparation
import Hilbert16.FramePolynomial.Pending.ContextPayloadLists
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.RawPackets.Pending.AtomicResidualPacketData.MappedRooms
import Hilbert16.Retest.FormalArray
/-! # Full fits through finite preparation trees

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127,245–313.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AtomicResidualPacketData
open Set Hilbert16.Blueprint Hilbert16.FrameMaps Hilbert16.FramePolynomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Fixed new-item guards transfer the full later fit. Explicit requirements
of the input are paid separately; those added by the preparation belong to
the resulting fit, so they can be passed to an outer preparation.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127,245–313. -/
def GuardedPreparationFits (C : PacketCore Tag F n b)
    (prepare : PacketRequest m n k b → PacketRequest m n k b) : Prop :=
  ∃ Y : ItemDomainLists m n b,
    ∀ K L O : PacketRequest m n k b, (prepare K).Refines O →
      (∀ U ∈ L.ordinaryDomainRequirements, U ∉ O.ordinaryDomainRequirements →
        closure O.ordinary.larger ⊆ U) →
      (∀ U : Set (ComplexSpace n), PacketRequest.NewBaseItemDomain C Y K L U →
        closure O.ordinary.larger ⊆ U) →
      OrdinaryRoomFits C O (prepare L)

/-- Domain pullbacks suffice when the preparation adds no explicit input
requirements. The identity map supplies the common core's full domain fit. -/
theorem GuardedPreparationFits.of_pullbacks (C : PacketCore Tag F n b)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (pulls : PreparationDomainPullbacks C prepare)
    (requirements : ∀ R U, U ∈ (prepare R).ordinaryDomainRequirements →
      U ∈ R.ordinaryDomainRequirements) : GuardedPreparationFits C prepare := by
  obtain ⟨Y₀, hY₀⟩ := preparedMapGuardedSourceFit_exists C C C
    (PreparedPacketEvaluationMap.identity C)
  obtain ⟨Y, hY⟩ := pulls Y₀
  refine ⟨Y, ?_⟩
  intro K L O hPO hrequirements hpay
  exact (hY₀ (prepare K) (prepare L) O hPO
    (fun U hU hn => hrequirements U (requirements L U hU) hn)
    (fun U hU => hpay U (hY K L U hU))).1

/-- An arbitrary side-weight raise preserves the stored map's guarded
full-fit transport. Its added explicit requirements are transported too. -/
theorem GuardedPreparationFits.raisedMap (C Q : PacketCore Tag F n b)
    (M : PreparedPacketEvaluationMap C Q) (w : PacketRequest m n k b → ℝ) :
    GuardedPreparationFits C (fun R => M.prepare (R.raiseSideWeight (w R))) := by
  obtain ⟨Y, hY⟩ := preparedMapGuardedSourceFit_exists C C Q M
  refine ⟨Y, ?_⟩
  intro K L O hPO hrequirements hpay
  change (M.prepare (K.raiseSideWeight (w K))).Refines O at hPO
  rw [M.prepare_raiseSideWeight] at hPO
  have hbare : (M.prepare K).Refines O :=
    (PacketRequest.growthExtension_raiseSideWeight (M.prepare K) (w K)).refines.trans hPO
  have hfit := (hY K L O hbare hrequirements hpay).1
  change OrdinaryRoomFits C O (M.prepare (L.raiseSideWeight (w L)))
  rw [M.prepare_raiseSideWeight]
  exact hfit

/-- The same domain pullbacks survive a side-weight raise because all item
keys, source-domain lists and ordinary requirements retain their values. -/
theorem preparedRaisedMap_domainPullbacks (C Q : PacketCore Tag F n b)
    (M : PreparedPacketEvaluationMap C Q)
    (pulls : PreparationDomainPullbacks C M.prepare)
    (w : PacketRequest m n k b → ℝ) :
    PreparationDomainPullbacks C (fun R => M.prepare (R.raiseSideWeight (w R))) := by
  intro X
  obtain ⟨Y, hY⟩ := pulls X
  refine ⟨Y, ?_⟩
  intro K L U hU
  apply hY K L U
  change PacketRequest.NewBaseItemDomain C X
    (M.prepare (K.raiseSideWeight (w K))) (M.prepare (L.raiseSideWeight (w L))) U at hU
  rw [M.prepare_raiseSideWeight K (w K), M.prepare_raiseSideWeight L (w L)] at hU
  rcases hU with ⟨t, ht, hn, hmem⟩ | ⟨x, hx, hn, hmem⟩ | ⟨u, hu, hn, hmem⟩
  · exact Or.inl ⟨t, ht, hn, hmem⟩
  · exact Or.inr (Or.inl ⟨x, hx, hn, hmem⟩)
  · exact Or.inr (Or.inr ⟨u, hu, hn, hmem⟩)

private theorem fits_union (C : PacketCore Tag F n b)
    {O L J : PacketRequest m n k b}
    (hL : OrdinaryRoomFits C O L) (hJ : OrdinaryRoomFits C O J) :
    OrdinaryRoomFits C O (Hilbert16.OwningSymbols.unionReq L J) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα hnew
    rcases hnew with ⟨hx, hn⟩ | ⟨u, hu, hn, hs, hl⟩ | ⟨t, ht, hn, a, ha, hc⟩
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact hL.1 sign α hα (Or.inl ⟨hx, hn⟩)
      · exact hJ.1 sign α hα (Or.inl ⟨hx, hn⟩)
    · rcases List.mem_append.mp hu with hu | hu
      · exact hL.1 sign α hα (Or.inr (Or.inl ⟨u, hu, hn, hs, hl⟩))
      · exact hJ.1 sign α hα (Or.inr (Or.inl ⟨u, hu, hn, hs, hl⟩))
    · rcases List.mem_append.mp ht with ht | ht
      · exact hL.1 sign α hα (Or.inr (Or.inr ⟨t, ht, hn, a, ha, hc⟩))
      · exact hJ.1 sign α hα (Or.inr (Or.inr ⟨t, ht, hn, a, ha, hc⟩))
  · intro U hU hn
    rcases List.mem_append.mp hU with hU | hU
    · exact hL.2.1 U hU hn
    · exact hJ.2.1 U hU hn
  · intro U hnew
    rcases hnew with ⟨t, ht, hn, hU⟩ | ⟨x, hx, hn, hU⟩ | ⟨u, hu, hn, hU⟩
    · rcases List.mem_append.mp ht with ht | ht
      · exact hL.2.2 U (Or.inl ⟨t, ht, hn, hU⟩)
      · exact hJ.2.2 U (Or.inl ⟨t, ht, hn, hU⟩)
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact hL.2.2 U (Or.inr (Or.inl ⟨x, hx, hn, hU⟩))
      · exact hJ.2.2 U (Or.inr (Or.inl ⟨x, hx, hn, hU⟩))
    · rcases List.mem_append.mp hu with hu | hu
      · exact hL.2.2 U (Or.inr (Or.inr ⟨u, hu, hn, hU⟩))
      · exact hJ.2.2 U (Or.inr (Or.inr ⟨u, hu, hn, hU⟩))

/-- A union preparation pays both branches on the same test room. -/
theorem GuardedPreparationFits.union (C : PacketCore Tag F n b)
    (f g : PacketRequest m n k b → PacketRequest m n k b)
    (hf : GuardedPreparationFits C f) (hg : GuardedPreparationFits C g) :
    GuardedPreparationFits C (fun R => Hilbert16.OwningSymbols.unionReq (f R) (g R)) := by
  obtain ⟨Yf, hYf⟩ := hf
  obtain ⟨Yg, hYg⟩ := hg
  obtain ⟨Z, _, _, _, hleft, hright⟩ := frameContextPayloadLists_exists C C Yf Yg
  refine ⟨Z, ?_⟩
  intro K L O hPO hrequirements hpay
  apply fits_union C
  · exact hYf K L O
      ((Hilbert16.OwningSymbols.unionReq_refines_left (f K) (g K)).trans hPO)
      hrequirements (fun U hU => hpay U (hleft K L U hU))
  · exact hYg K L O
      ((Hilbert16.OwningSymbols.unionReq_refines_right (f K) (g K)).trans hPO)
      hrequirements (fun U hU => hpay U (hright K L U hU))

/-- The inner full fit pays its generated explicit requirements before the
outer preparation is applied. Its domain pullbacks pay the outer item guards. -/
theorem GuardedPreparationFits.comp (C : PacketCore Tag F n b)
    (f g : PacketRequest m n k b → PacketRequest m n k b)
    (hf : GuardedPreparationFits C f) (hg : GuardedPreparationFits C g)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (f R))
    (pulls : PreparationDomainPullbacks C g) :
    GuardedPreparationFits C (fun R => f (g R)) := by
  obtain ⟨Yf, hYf⟩ := hf
  obtain ⟨Yg, hYg⟩ := hg
  obtain ⟨Yfg, hYfg⟩ := pulls Yf
  obtain ⟨Z, _, _, _, hleft, hright⟩ := frameContextPayloadLists_exists C C Yg Yfg
  refine ⟨Z, ?_⟩
  intro K L O hPO hrequirements hpay
  have hfitg : OrdinaryRoomFits C O (g L) :=
    hYg K L O ((refines (g K)).trans hPO) hrequirements
      (fun U hU => hpay U (hleft K L U hU))
  exact hYf (g K) (g L) O hPO hfitg.2.1
    (fun U hU => hpay U (hright K L U (hYfg K L U hU)))

/-- All three branches of each finite source extension transfer complete
fits, retaining explicit requirements added by every earlier source. -/
theorem GuardedPreparationFits.finite (C : PacketCore Tag F n b) (r : ℕ) :
    ∀ (prepare : PacketRequest m n k b → PacketRequest m n k b)
      (source : Fin r → PacketRequest m n k b → PacketRequest m n k b),
      GuardedPreparationFits C prepare →
      (∀ R : PacketRequest m n k b, R.Refines (prepare R)) →
      (∀ j, GuardedPreparationFits C (source j)) →
      (∀ j, PreparationDomainPullbacks C (source j)) →
      GuardedPreparationFits C (frameFiniteSourceLibraryPreparation r prepare source) ∧
      ∀ R : PacketRequest m n k b,
        R.Refines (frameFiniteSourceLibraryPreparation r prepare source R) := by
  induction r with
  | zero => intro prepare source hf hr hfs hps; exact ⟨hf, hr⟩
  | succ r ih =>
      intro prepare source hf hr hfs hps
      let preparedPrefix := frameFiniteSourceLibraryPreparation r prepare (fun j => source j.castSucc)
      have hprefix := ih prepare (fun j => source j.castSucc) hf hr
        (fun j => hfs j.castSucc) (fun j => hps j.castSucc)
      refine ⟨GuardedPreparationFits.union C _ _
        (GuardedPreparationFits.union C _ _ hprefix.1 (hfs (Fin.last r)))
        (GuardedPreparationFits.comp C _ _ hprefix.1 (hfs (Fin.last r))
          hprefix.2 (hps (Fin.last r))), ?_⟩
      intro R
      exact (hprefix.2 R).trans
        ((Hilbert16.OwningSymbols.unionReq_refines_left (preparedPrefix R) (source (Fin.last r) R)).trans
          (Hilbert16.OwningSymbols.unionReq_refines_left
            (Hilbert16.OwningSymbols.unionReq (preparedPrefix R) (source (Fin.last r) R))
            (preparedPrefix (source (Fin.last r) R))))

end Hilbert16.RawPackets.AtomicResidualPacketData
