import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Pending.BaseItemBudget
import Hilbert16.IndependentDerivatives.Pending.BaseItemNhds
import Hilbert16.OrdinaryPacketPackages.Pending.InitialSourceBaseDomainPullback
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanTwoCallUses
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.RequestUnion
/-! # Finite domain pullbacks through different source trees -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private def baseLists (C : PacketCore Tag F n b) (X : ItemDomainLists m n b) :
    ItemDomainLists m n b where
  transition := X.baseTransition C
  label := X.baseLabel C
  use := X.baseUse C
  transition_nhds := (X.base_nhds C).1
  label_nhds := (X.base_nhds C).2.1
  use_nhds := (X.base_nhds C).2.2
  transition_budget := X.baseTransition_budget C
  transition_open := X.baseTransition_open C
  label_open := X.baseLabel_open C
  use_open := X.baseUse_open C

private theorem changeCore (C M : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {K L : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    (h : PacketRequest.NewBaseItemDomain C X K L U) :
    PacketRequest.NewBaseItemDomain M (baseLists C X) K L U := by
  rcases h with ⟨t, ht, hn, hU⟩ | ⟨x, hx, hn, hU⟩ | ⟨u, hu, hn, hU⟩
  · exact Or.inl ⟨t, ht, hn, List.mem_append_right _ hU⟩
  · exact Or.inr (Or.inl ⟨x, hx, hn, List.mem_append_right _ hU⟩)
  · exact Or.inr (Or.inr ⟨u, hu, hn, List.mem_append_right _ hU⟩)

/-- Fixed payloads on one core pull back through initial source plans built
on another core. The source tree and the core reading coefficient and item
domains need not agree. The finite lists are chosen before both requests.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127. -/
theorem initialSourcePlan_crossCoreDomains_exists
    (C M : PacketCore Tag F n b) (Y : ItemDomainLists m n b) :
    ∃ X : ItemDomainLists m n b,
      ∀ (K L : PacketRequest m n k b) (U : Set (ComplexSpace n)),
        PacketRequest.NewBaseItemDomain M Y
          (buildInitialSourcePlan C K).working (buildInitialSourcePlan C L).working U →
        PacketRequest.NewBaseItemDomain M X K L U := by
  obtain ⟨X, _, _, _, hX⟩ := initialSourcePlan_pullbackBaseDomains_exists C (baseLists M Y)
  refine ⟨baseLists C X, ?_⟩
  intro K L U hU
  exact changeCore C M X (hX K L U (changeCore M C Y hU))

private def appendLists (X Y : ItemDomainLists m n b) : ItemDomainLists m n b where
  transition := fun t => X.transition t ++ Y.transition t
  label := fun x => X.label x ++ Y.label x
  use := fun u => X.use u ++ Y.use u
  transition_nhds := fun t U h => (List.mem_append.mp h).elim
    (X.transition_nhds t U) (Y.transition_nhds t U)
  label_nhds := fun x U h => (List.mem_append.mp h).elim (X.label_nhds x U) (Y.label_nhds x U)
  use_nhds := fun u U h => (List.mem_append.mp h).elim (X.use_nhds u U) (Y.use_nhds u U)
  transition_budget := fun t B U hB h => (List.mem_append.mp h).elim
    (fun h => List.mem_append_left _ (X.transition_budget t B U hB h))
    (fun h => List.mem_append_right _ (Y.transition_budget t B U hB h))
  transition_open := fun t U h => (List.mem_append.mp h).elim
    (X.transition_open t U) (Y.transition_open t U)
  label_open := fun x U h => (List.mem_append.mp h).elim (X.label_open x U) (Y.label_open x U)
  use_open := fun u U h => (List.mem_append.mp h).elim (X.use_open u U) (Y.use_open u U)

private theorem append_left (C : PacketCore Tag F n b) (X Y : ItemDomainLists m n b)
    {K L : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    (h : PacketRequest.NewBaseItemDomain C X K L U) :
    PacketRequest.NewBaseItemDomain C (appendLists X Y) K L U := by
  rcases h with ⟨t, ht, hn, hU⟩ | ⟨x, hx, hn, hU⟩ | ⟨u, hu, hn, hU⟩
  all_goals
    rcases List.mem_append.mp hU with hU | hU
    · first
      | exact Or.inl ⟨t, ht, hn, List.mem_append_left _ hU⟩
      | exact Or.inr (Or.inl ⟨x, hx, hn, List.mem_append_left _ hU⟩)
      | exact Or.inr (Or.inr ⟨u, hu, hn, List.mem_append_left _ hU⟩)
    · first
      | exact Or.inl ⟨t, ht, hn, List.mem_append_right _ (List.mem_append_left _ hU)⟩
      | exact Or.inr (Or.inl ⟨x, hx, hn, List.mem_append_right _ (List.mem_append_left _ hU)⟩)
      | exact Or.inr (Or.inr ⟨u, hu, hn, List.mem_append_right _ (List.mem_append_left _ hU)⟩)

private theorem append_right (C : PacketCore Tag F n b) (X Y : ItemDomainLists m n b)
    {K L : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    (h : PacketRequest.NewBaseItemDomain C Y K L U) :
    PacketRequest.NewBaseItemDomain C (appendLists X Y) K L U := by
  rcases h with ⟨t, ht, hn, hU⟩ | ⟨x, hx, hn, hU⟩ | ⟨u, hu, hn, hU⟩
  all_goals
    rcases List.mem_append.mp hU with hU | hU
    · first
      | exact Or.inl ⟨t, ht, hn, List.mem_append_left _ hU⟩
      | exact Or.inr (Or.inl ⟨x, hx, hn, List.mem_append_left _ hU⟩)
      | exact Or.inr (Or.inr ⟨u, hu, hn, List.mem_append_left _ hU⟩)
    · first
      | exact Or.inl ⟨t, ht, hn, List.mem_append_right _ (List.mem_append_right _ hU)⟩
      | exact Or.inr (Or.inl ⟨x, hx, hn, List.mem_append_right _ (List.mem_append_right _ hU)⟩)
      | exact Or.inr (Or.inr ⟨u, hu, hn, List.mem_append_right _ (List.mem_append_right _ hU)⟩)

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

/-- A literal finite join of native source plans has fixed domain pullback
lists for any common core reading those generated items. Different native
trees, repeated members and all three classes of generated items are kept.
Only the exact finite items of each plan are used; rooms are not identified.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127; 11-counting.tex:838–871. -/
theorem literalSourcePlans_crossCoreDomains_exists
    {β : Type} (C : PacketCore Tag F n b) (M : β → PacketCore Tag F n b)
    (W : β → PacketRequest m n k b → PacketRequest m n k b)
    (hitems : ∀ i R, (W i R).labels = (buildInitialSourcePlan (M i) R).working.labels ∧
      (W i R).domainUses = (buildInitialSourcePlan (M i) R).working.domainUses ∧
      (W i R).transitions = (buildInitialSourcePlan (M i) R).working.transitions)
    (l : List β) (Y : ItemDomainLists m n b) :
    ∃ X : ItemDomainLists m n b,
      ∀ (K L : PacketRequest m n k b) (U : Set (ComplexSpace n)),
        PacketRequest.NewBaseItemDomain C Y
          (l.foldr (fun i acc => OwningSymbols.unionReq (W i K) acc) K)
          (l.foldr (fun i acc => OwningSymbols.unionReq (W i L) acc) L) U →
        PacketRequest.NewBaseItemDomain C X K L U := by
  induction l with
  | nil => exact ⟨Y, fun _ _ _ h => h⟩
  | cons i l ih =>
    obtain ⟨X₀, hX₀⟩ := initialSourcePlan_crossCoreDomains_exists (M i) C Y
    obtain ⟨X₁, hX₁⟩ := ih
    refine ⟨appendLists X₀ X₁, ?_⟩
    intro K L U hU
    rcases union_cases C Y hU with hU | hU
    · apply append_left C X₀ X₁
      apply hX₀ K L U
      simpa only [PacketRequest.NewBaseItemDomain,
        (hitems i K).1, (hitems i K).2.1, (hitems i K).2.2,
        (hitems i L).1, (hitems i L).2.1, (hitems i L).2.2] using hU
    · exact append_right C X₀ X₁ (hX₁ K L U hU)

end Hilbert16.FramePolynomial
