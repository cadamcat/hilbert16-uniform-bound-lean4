import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.FrameMaps.FiniteSourcePreparation
import Hilbert16.FramePolynomial.Pending.ContextPayloadLists
import Hilbert16.FramePolynomial.Pending.MonomialPreparationDomains
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.RawPackets.AtomicConcreteCohortLiteralDomains
/-! # Domain pullbacks for recursive finite source preparations

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127,315–354.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial.NativeFiniteRooms
open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FrameMaps

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every fixed list of domains of generated items has fixed caller lists. -/
def PullsDomains (C : PacketCore Tag F n b)
    (prepare : PacketRequest m n k b → PacketRequest m n k b) : Prop :=
  ∀ Y : ItemDomainLists m n b, ∃ Z : ItemDomainLists m n b,
    ∀ (K L : PacketRequest m n k b) (U : Set (ComplexSpace n)),
      PacketRequest.NewBaseItemDomain C Y (prepare K) (prepare L) U →
      PacketRequest.NewBaseItemDomain C Z K L U

private theorem union_cases (C : PacketCore Tag F n b) (Y : ItemDomainLists m n b)
    {K₀ K₁ L₀ L₁ : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    (h : PacketRequest.NewBaseItemDomain C Y
      (OwningSymbols.unionReq K₀ K₁) (OwningSymbols.unionReq L₀ L₁) U) :
    PacketRequest.NewBaseItemDomain C Y K₀ L₀ U ∨
      PacketRequest.NewBaseItemDomain C Y K₁ L₁ U := by
  rcases h with ⟨t, ht, hn, hU⟩ | ⟨x, hx, hn, hU⟩ | ⟨u, hu, hn, hU⟩
  · rcases List.mem_append.mp ht with ht | ht
    · exact Or.inl (Or.inl ⟨t, ht, fun h => hn (List.mem_append_left _ h), hU⟩)
    · exact Or.inr (Or.inl ⟨t, ht, fun h => hn (List.mem_append_right _ h), hU⟩)
  · rcases Finset.mem_union.mp hx with hx | hx
    · exact Or.inl (Or.inr (Or.inl ⟨x, hx, fun h => hn (Finset.mem_union_left _ h), hU⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨x, hx, fun h => hn (Finset.mem_union_right _ h), hU⟩))
  · rcases List.mem_append.mp hu with hu | hu
    · exact Or.inl (Or.inr (Or.inr ⟨u, hu, fun h => hn (List.mem_append_left _ h), hU⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u, hu, fun h => hn (List.mem_append_right _ h), hU⟩))

/-- Pullbacks compose on the actual intermediate requests. -/
theorem PullsDomains.comp (C : PacketCore Tag F n b)
    (f g : PacketRequest m n k b → PacketRequest m n k b)
    (hf : PullsDomains C f) (hg : PullsDomains C g) :
    PullsDomains C (fun R => f (g R)) := by
  intro Y
  obtain ⟨Y₁, hY₁⟩ := hf Y
  obtain ⟨Z, hZ⟩ := hg Y₁
  exact ⟨Z, fun K L U h => hZ K L U (hY₁ (g K) (g L) U h)⟩

/-- A finite union retains the pullbacks of both of its branches. -/
theorem PullsDomains.union (C : PacketCore Tag F n b)
    (f g : PacketRequest m n k b → PacketRequest m n k b)
    (hf : PullsDomains C f) (hg : PullsDomains C g) :
    PullsDomains C (fun R => OwningSymbols.unionReq (f R) (g R)) := by
  intro Y
  obtain ⟨Y₀, hY₀⟩ := hf Y
  obtain ⟨Y₁, hY₁⟩ := hg Y
  obtain ⟨Z, _, _, _, hleft, hright⟩ := frameContextPayloadLists_exists C C Y₀ Y₁
  refine ⟨Z, ?_⟩
  intro K L U h
  rcases union_cases C Y h with h | h
  · exact hleft K L U (hY₀ K L U h)
  · exact hright K L U (hY₁ K L U h)

/-- Recursive finite source preparation pulls back every generated domain,
including the prefix repeated on a displayed-source input. -/
theorem PullsDomains.finite (C : PacketCore Tag F n b) (r : ℕ) :
    ∀ (prepare : PacketRequest m n k b → PacketRequest m n k b)
      (source : Fin r → PacketRequest m n k b → PacketRequest m n k b),
      PullsDomains C prepare → (∀ j, PullsDomains C (source j)) →
      PullsDomains C (frameFiniteSourceLibraryPreparation r prepare source) := by
  induction r with
  | zero => intro prepare source hp _; exact hp
  | succ r ih =>
      intro prepare source hp hs
      let preparedPrefix := frameFiniteSourceLibraryPreparation r prepare (fun j => source j.castSucc)
      have hprefix : PullsDomains C preparedPrefix :=
        ih prepare (fun j => source j.castSucc) hp (fun j => hs j.castSucc)
      exact PullsDomains.union C _ _
        (PullsDomains.union C preparedPrefix (source (Fin.last r)) hprefix (hs (Fin.last r)))
        (PullsDomains.comp C preparedPrefix (source (Fin.last r)) hprefix (hs (Fin.last r)))

/-- The displayed preparation has domain pullbacks on an arbitrary reading
core, before either input request is selected. -/
theorem displayed_pullsDomains (C M : PacketCore Tag F n b) (γ : Space m)
    (coeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (rep : ∀ sign j i, OrdinaryCoefficient n b (coeff sign j i))
    (w : PacketRequest m n k b → ℝ) :
    PullsDomains M (fun R => Hilbert16.ExponentialMonomial.displayedSourceRequest F C γ coeff rep
      (R.raiseSideWeight (w R))) := by
  intro Y
  obtain ⟨Z, hZ⟩ := frameMonomialPreparation_domains_exists C M γ coeff rep Y
  exact ⟨Z, fun K L U h => hZ K L (w K) (w L) U h⟩

end Hilbert16.FramePolynomial.NativeFiniteRooms
