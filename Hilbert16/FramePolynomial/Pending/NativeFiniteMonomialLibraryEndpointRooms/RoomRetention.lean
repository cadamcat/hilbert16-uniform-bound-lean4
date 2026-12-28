import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FrameMaps.FiniteSourcePreparation
import Hilbert16.FramePolynomial.Pending.ContextPayloadLists
import Hilbert16.FramePolynomial.Pending.NativeFiniteMonomialLibraryEndpointRooms.DomainPullback
import Hilbert16.OwningSymbols.FiniteRequestUnion
/-! # Composition of finite room retention

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial.NativeFiniteRooms
open Set Hilbert16.Blueprint Hilbert16.FrameMaps
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Preparation narrows each of its two input boxes. -/
def ShrinksRooms (f : PacketRequest m n k b → PacketRequest m n k b) : Prop :=
  ∀ R, (f R).ordinary.smaller ⊆ R.ordinary.smaller ∧
    (f R).ordinary.larger ⊆ R.ordinary.larger

/-- Fixed new-item guards retain every later input room lying in the
old prepared room. The later input room is the whole room being retained. -/
def KeepsRooms (C : PacketCore Tag F n b)
    (f : PacketRequest m n k b → PacketRequest m n k b) : Prop :=
  ∃ Y : ItemDomainLists m n b,
    ∀ K L : PacketRequest m n k b,
      L.ordinary.smaller ⊆ (f K).ordinary.smaller →
      L.ordinary.larger ⊆ (f K).ordinary.larger →
      (∀ U : Set (ComplexSpace n), PacketRequest.NewBaseItemDomain C Y K L U →
        closure L.ordinary.larger ⊆ U) →
      L.ordinary.smaller ⊆ (f L).ordinary.smaller ∧
        L.ordinary.larger ⊆ (f L).ordinary.larger

/-- Room retention composes, using domain pullbacks on the inner preparation. -/
theorem KeepsRooms.comp (C : PacketCore Tag F n b)
    (f g : PacketRequest m n k b → PacketRequest m n k b)
    (hf : KeepsRooms C f) (hg : KeepsRooms C g)
    (hsf : ShrinksRooms f) (hsg : ShrinksRooms g) (hpg : PullsDomains C g) :
    KeepsRooms C (fun R => f (g R)) := by
  obtain ⟨Yf, hYf⟩ := hf
  obtain ⟨Yg, hYg⟩ := hg
  obtain ⟨Yfg, hYfg⟩ := hpg Yf
  obtain ⟨Z, _, _, _, hleft, hright⟩ := frameContextPayloadLists_exists C C Yg Yfg
  refine ⟨Z, ?_⟩
  intro K L hs hl hpay
  have hgs := hYg K L (hs.trans (hsf (g K)).1) (hl.trans (hsf (g K)).2)
    (fun U h => hpay U (hleft K L U h))
  have hsmall : (g L).ordinary.smaller = L.ordinary.smaller :=
    Subset.antisymm (hsg L).1 hgs.1
  have hlarge : (g L).ordinary.larger = L.ordinary.larger :=
    Subset.antisymm (hsg L).2 hgs.2
  have hfs := hYf (g K) (g L)
    (by rw [hsmall]; exact hs) (by rw [hlarge]; exact hl) (by
      intro U hU
      rw [hlarge]
      exact hpay U (hright K L U (hYfg K L U hU)))
  exact ⟨hgs.1.trans hfs.1, hgs.2.trans hfs.2⟩

/-- Room retention keeps both branches of a literal request union. -/
theorem KeepsRooms.union (C : PacketCore Tag F n b)
    (f g : PacketRequest m n k b → PacketRequest m n k b)
    (hf : KeepsRooms C f) (hg : KeepsRooms C g) :
    KeepsRooms C (fun R => OwningSymbols.unionReq (f R) (g R)) := by
  obtain ⟨Yf, hYf⟩ := hf
  obtain ⟨Yg, hYg⟩ := hg
  obtain ⟨Z, _, _, _, hleft, hright⟩ := frameContextPayloadLists_exists C C Yf Yg
  refine ⟨Z, ?_⟩
  intro K L hs hl hpay
  have hfs := hYf K L (hs.trans inter_subset_left) (hl.trans inter_subset_left)
    (fun U h => hpay U (hleft K L U h))
  have hgs := hYg K L (hs.trans inter_subset_right) (hl.trans inter_subset_right)
    (fun U h => hpay U (hright K L U h))
  exact ⟨fun z hz => ⟨hfs.1 hz, hgs.1 hz⟩, fun z hz => ⟨hfs.2 hz, hgs.2 hz⟩⟩

/-- Composition of preparations still narrows both input boxes. -/
theorem ShrinksRooms.comp (f g : PacketRequest m n k b → PacketRequest m n k b)
    (hf : ShrinksRooms f) (hg : ShrinksRooms g) : ShrinksRooms (fun R => f (g R)) :=
  fun R => ⟨(hf (g R)).1.trans (hg R).1, (hf (g R)).2.trans (hg R).2⟩

/-- The union's intersection room lies in either branch's input room. -/
theorem ShrinksRooms.union (f g : PacketRequest m n k b → PacketRequest m n k b)
    (hf : ShrinksRooms f) : ShrinksRooms (fun R => OwningSymbols.unionReq (f R) (g R)) :=
  fun R => ⟨inter_subset_left.trans (hf R).1, inter_subset_left.trans (hf R).2⟩

/-- Finite recursive preparation retains every later input room allowed by
its fixed domain guards. All three branches occur at every recursive step. -/
theorem KeepsRooms.finite (C : PacketCore Tag F n b) (r : ℕ) :
    ∀ (prepare : PacketRequest m n k b → PacketRequest m n k b)
      (source : Fin r → PacketRequest m n k b → PacketRequest m n k b),
      KeepsRooms C prepare → ShrinksRooms prepare → PullsDomains C prepare →
      (∀ j, KeepsRooms C (source j)) → (∀ j, ShrinksRooms (source j)) →
      (∀ j, PullsDomains C (source j)) →
      KeepsRooms C (frameFiniteSourceLibraryPreparation r prepare source) ∧
      ShrinksRooms (frameFiniteSourceLibraryPreparation r prepare source) := by
  induction r with
  | zero => intro prepare source hk hs hp hks hss hps; exact ⟨hk, hs⟩
  | succ r ih =>
      intro prepare source hk hs hp hks hss hps
      let preparedPrefix := frameFiniteSourceLibraryPreparation r prepare (fun j => source j.castSucc)
      have hprefix := ih prepare (fun j => source j.castSucc) hk hs hp
        (fun j => hks j.castSucc) (fun j => hss j.castSucc) (fun j => hps j.castSucc)
      refine ⟨KeepsRooms.union C _ _
        (KeepsRooms.union C _ _ hprefix.1 (hks (Fin.last r)))
        (KeepsRooms.comp C _ _ hprefix.1 (hks (Fin.last r)) hprefix.2
          (hss (Fin.last r)) (hps (Fin.last r))), ?_⟩
      exact ShrinksRooms.union _ _ (ShrinksRooms.union _ _ hprefix.2)

end Hilbert16.FramePolynomial.NativeFiniteRooms
