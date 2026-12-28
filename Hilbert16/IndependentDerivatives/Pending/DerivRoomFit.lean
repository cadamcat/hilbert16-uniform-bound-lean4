import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NewLabelDomains
import Hilbert16.Blueprint.Pending.PreparationRoomFitOfItems
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Pending.GuardedPartMono
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.IndependentDerivatives.RootPrepareMono
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
/-!
# The room fit of the derivative preparation

Source: 03-separation.tex:91–112,1146–1162; 04-calculus.tex:46–77,95–127,280–313.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Set Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A base item of the guarded parts of two requests that the later one adds is a new item of the
two requests. The guarded part keeps the transitions and room of its request, adds the same signed
zero labels on both sides and filters the domain uses by a predicate on the use alone, so a use of the later guarded part that the earlier
one lacks is a use of the later request that the earlier one lacks. -/
private theorem newItem_of_guardedBase {C core : PacketCore Tag F n b} {X : ItemDomainLists m n b}
    (ht : ∀ t, ∀ U ∈ X.baseTransition C t, U ∈ core.transitionDomains t)
    (hl : ∀ x, ∀ U ∈ X.baseLabel C x, U ∈ core.labelDomains x)
    (hu : ∀ u, ∀ U ∈ X.baseUse C u, U ∈ core.useDomains u)
    {R R' : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    (h : PacketRequest.NewBaseItemDomain C X (guardedPart R) (guardedPart R') U) :
    PacketRequest.NewItemDomain core R R' U := by
  unfold PacketRequest.NewItemDomain
  rcases h with ⟨t, ht₁, ht₂, hU⟩ | ⟨x, hx₁, hx₂, hU⟩ | ⟨u, hu₁, hu₂, hU⟩
  · exact Or.inl ⟨t, ht₁, ht₂, ht t U hU⟩
  · have old : x ∈ R'.labels := (guardedPart_label_cases hx₁).resolve_right
      (fun zero => hx₂ (guardedPart_zeros R zero))
    exact Or.inr (Or.inl ⟨x, old, fun hR => hx₂ (guardedPart_label hR), hl x U hU⟩)
  · have h₁ := List.mem_filter.mp hu₁
    exact Or.inr (Or.inr ⟨u, h₁.1, fun hR => hu₂ (List.mem_filter.mpr ⟨hR, h₁.2⟩), hu u U hU⟩)

/-- A new item of a base demand (a domain of the base core's item lists that a demand adds) is a new
item of the request when the core lists the base domains item by item. -/
private theorem newItem_of_base {C core : PacketCore Tag F n b} {X : ItemDomainLists m n b}
    (ht : ∀ t, ∀ U ∈ X.baseTransition C t, U ∈ core.transitionDomains t)
    (hl : ∀ x, ∀ U ∈ X.baseLabel C x, U ∈ core.labelDomains x)
    (hu : ∀ u, ∀ U ∈ X.baseUse C u, U ∈ core.useDomains u)
    {R R' : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    (h : PacketRequest.NewItemDomain C R R' U) : PacketRequest.NewItemDomain core R R' U := by
  unfold PacketRequest.NewItemDomain at h ⊢
  rcases h with ⟨t, ht₁, ht₂, hU⟩ | ⟨x, hx₁, hx₂, hU⟩ | ⟨u, hu₁, hu₂, hU⟩
  · exact Or.inl ⟨t, ht₁, ht₂, ht t U (List.mem_append_left _ (List.mem_append_right _ hU))⟩
  · exact Or.inr (Or.inl ⟨x, hx₁, hx₂, hl x U (List.mem_append_left _ (List.mem_append_right _ hU))⟩)
  · exact Or.inr (Or.inr ⟨u, hu₁, hu₂, hu u U (List.mem_append_left _ (List.mem_append_right _ hU))⟩)

/-- A new label of the core's requests is a new item of the request, by the item lists of the
base core (the coefficient domain of a terminal label is listed for the item that introduces it). -/
private theorem newLabel_newItem {C core : PacketCore Tag F n b} {X : ItemDomainLists m n b}
    (ht : ∀ t, ∀ U ∈ X.baseTransition C t, U ∈ core.transitionDomains t)
    (hl : ∀ x, ∀ U ∈ X.baseLabel C x, U ∈ core.labelDomains x)
    (hu : ∀ u, ∀ U ∈ X.baseUse C u, U ∈ core.useDomains u)
    {R R' : PacketRequest m n k b} {sign : Bool} {α : PacketLabel m} (hα : α.1 = Fin.last m)
    (h : PacketRequest.NewLabel C R R' sign α) :
    PacketRequest.NewItemDomain core R R' (C.coefficient sign (α.terminalExponent hα)).domain := by
  unfold PacketRequest.NewItemDomain
  rcases PacketRequest.newLabel_domain_mem C hα h with
    ⟨x, hx₁, hx₂, hU⟩ | ⟨u, hu₁, hu₂, hU⟩ | ⟨t, ht₁, ht₂, hU⟩
  · exact Or.inr (Or.inl ⟨x, hx₁, hx₂,
      hl x _ (List.mem_append_left _ (List.mem_append_left _ hU))⟩)
  · exact Or.inr (Or.inr ⟨u, hu₁, hu₂,
      hu u _ (List.mem_append_left _ (List.mem_append_left _ hU))⟩)
  · exact Or.inl ⟨t, ht₁, ht₂, ht t _ (List.mem_append_left _ (List.mem_append_left _ hU))⟩

/-- A new label of a union is a new label of one of its two parts. -/
private theorem newLabel_union_split (C : PacketCore Tag F n b)
    {R D R' D' : PacketRequest m n k b} {sign : Bool} {α : PacketLabel m}
    (h : PacketRequest.NewLabel C (unionReq R D) (unionReq R' D') sign α) :
    PacketRequest.NewLabel C R R' sign α ∨ PacketRequest.NewLabel C D D' sign α := by
  unfold PacketRequest.NewLabel at h ⊢
  simp only [unionReq, Finset.mem_union, List.mem_append] at h
  rcases h with ⟨h₁, h₂⟩ | ⟨u, hu₁, hu₂, hs, hl⟩ | ⟨t, ht₁, ht₂, hw⟩
  · rcases h₁ with h₁ | h₁
    · exact Or.inl (Or.inl ⟨h₁, fun h => h₂ (Or.inl h)⟩)
    · exact Or.inr (Or.inl ⟨h₁, fun h => h₂ (Or.inr h)⟩)
  · rcases hu₁ with hu₁ | hu₁
    · exact Or.inl (Or.inr (Or.inl ⟨u, hu₁, fun h => hu₂ (Or.inl h), hs, hl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨u, hu₁, fun h => hu₂ (Or.inr h), hs, hl⟩))
  · rcases ht₁ with ht₁ | ht₁
    · exact Or.inl (Or.inr (Or.inr ⟨t, ht₁, fun h => ht₂ (Or.inl h), hw⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨t, ht₁, fun h => ht₂ (Or.inr h), hw⟩))

/-- A new item domain of a union is a new item domain of one of its two parts. -/
private theorem newItem_union_split (C : PacketCore Tag F n b)
    {R D R' D' : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    (h : PacketRequest.NewItemDomain C (unionReq R D) (unionReq R' D') U) :
    PacketRequest.NewItemDomain C R R' U ∨ PacketRequest.NewItemDomain C D D' U := by
  unfold PacketRequest.NewItemDomain at h ⊢
  simp only [unionReq, Finset.mem_union, List.mem_append] at h
  rcases h with ⟨t, ht₁, ht₂, hU⟩ | ⟨x, hx₁, hx₂, hU⟩ | ⟨u, hu₁, hu₂, hU⟩
  · rcases ht₁ with ht₁ | ht₁
    · exact Or.inl (Or.inl ⟨t, ht₁, fun h => ht₂ (Or.inl h), hU⟩)
    · exact Or.inr (Or.inl ⟨t, ht₁, fun h => ht₂ (Or.inr h), hU⟩)
  · rcases hx₁ with hx₁ | hx₁
    · exact Or.inl (Or.inr (Or.inl ⟨x, hx₁, fun h => hx₂ (Or.inl h), hU⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨x, hx₁, fun h => hx₂ (Or.inr h), hU⟩))
  · rcases hu₁ with hu₁ | hu₁
    · exact Or.inl (Or.inr (Or.inr ⟨u, hu₁, fun h => hu₂ (Or.inl h), hU⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u, hu₁, fun h => hu₂ (Or.inr h), hU⟩))

/- Proof sketch. `rootPrepare hm T R = unionReq R (T.demand (guardedPart R) _)` (RootRequest.lean:38). The guarded
part filters the uses by a predicate on the use alone, adds the fixed zero labels and keeps everything else, so an item of `guardedPart R'` that
`guardedPart R` lacks is an item of `R'` that `R` lacks; with `ht`, `hl`, `hu`, a `NewBaseItemDomain C X` of the guarded
parts is a `PacketRequest.NewItemDomain core R R'` (the base lists are among the core's lists). Apply `hX` at `guardedPart R ⊑ guardedPart R'`
(`guardedPart_mono`, Pending/GuardedPartMono.lean). First conjunct: `preparationRoomFit_of_itemDomains`
(Blueprint/Pending/PreparationRoomFitOfItems.lean) with `hmono := fun R R' h => rootPrepare_mono hm T h`; `unionReq`
takes the union of labels and appends uses, transitions and requirements (OwningSymbols/RequestUnion.lean:45), so an item
of `rootPrepare hm T R'` beyond `rootPrepare hm T R` is an item of `R'` beyond `R` (then the first two summands of the
base lists: `labelTerminalDomains`, `transitionWindowDomains`, and `C`'s own lists) or an item of the demand at
`guardedPart R'` beyond the demand at `guardedPart R` (then `hX` parts 1 and 3); `hlabels` uses
`PacketRequest.newLabel_domain_mem`; `hrequirements`: a requirement of the later preparation outside `R'`'s is the
demand's, and outside the earlier preparation's it is outside the earlier demand's, and `guardedPart R'` has `R'`'s
requirements: `hX` part 2. Second conjunct: the room of `unionReq X Y` is the intersection of the rooms (both boxes); a point of
`R.ordinary.larger ∩ (T.demand (guardedPart R) _).ordinary.larger` in `V ⊆ R'.ordinary.larger` lies in `R'`'s larger box
and in `(T.demand (guardedPart R') _).ordinary.larger` by `hX` part 4 at `V` (its hypothesis from the given one, the
guarded parts having the rooms of `R`, `R'`); the smaller boxes the same way at `W ⊆ R'.ordinary.smaller` (`hX` part 4 at `(W, V)`).
Source: 03-separation.tex:91–112,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/
/-- The preparation of the derivative core by a root tail has the room-fit sidecar when the core lists (at least) the base
domains of the tail's demand item by item, and its room cuts are idle on a later room inside the lists of the new items.
Source: 03-separation.tex:91–112,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/
theorem derivRoomFit {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D ⟨0, hm⟩ 0 g)
    (core : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (hX : ∀ (L R : PacketRequest m n k b) (hL : PrefixTailRequest ⟨0, hm⟩ 0 L)
      (hR : PrefixTailRequest ⟨0, hm⟩ 0 R), L.Refines R →
        DemandItemFits C X L R (T.demand L hL) (T.demand R hR))
    (ht : ∀ t, ∀ U ∈ X.baseTransition C t, U ∈ core.transitionDomains t)
    (hl : ∀ x, ∀ U ∈ X.baseLabel C x, U ∈ core.labelDomains x)
    (hu : ∀ u, ∀ U ∈ X.baseUse C u, U ∈ core.useDomains u) :
    PreparationRoomFit C core (rootPrepare hm T) ∧
      ∀ R R' : PacketRequest m n k b, R.Refines R' →
        ∀ V W : Set (ComplexSpace n), V ⊆ R'.ordinary.larger → W ⊆ R'.ordinary.smaller → W ⊆ V →
        (∀ U, PacketRequest.NewItemDomain core R R' U → closure V ⊆ U) →
        (rootPrepare hm T R).ordinary.larger ∩ V ⊆ (rootPrepare hm T R').ordinary.larger ∧
          (rootPrepare hm T R).ordinary.smaller ∩ W ⊆ (rootPrepare hm T R').ordinary.smaller := by
  have hfit : ∀ R R' : PacketRequest m n k b, R.Refines R' →
      DemandItemFits C X (guardedPart R) (guardedPart R')
        (T.demand (guardedPart R) (rootTailRequest hm (guardedPart R)))
        (T.demand (guardedPart R') (rootTailRequest hm (guardedPart R'))) :=
    fun R R' h => hX (guardedPart R) (guardedPart R') (rootTailRequest hm (guardedPart R))
      (rootTailRequest hm (guardedPart R')) (guardedPart_mono h)
  have hlarger : ∀ Q : PacketRequest m n k b,
      (rootPrepare hm T Q).ordinary.larger = Q.ordinary.larger ∩
        (T.demand (guardedPart Q) (rootTailRequest hm (guardedPart Q))).ordinary.larger :=
    fun Q => rfl
  have hsmaller : ∀ Q : PacketRequest m n k b,
      (rootPrepare hm T Q).ordinary.smaller = Q.ordinary.smaller ∩
        (T.demand (guardedPart Q) (rootTailRequest hm (guardedPart Q))).ordinary.smaller :=
    fun Q => rfl
  have hlabels : ∀ R R' : PacketRequest m n k b, R.Refines R' →
      ∀ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m),
        PacketRequest.NewLabel C (rootPrepare hm T R) (rootPrepare hm T R') sign α →
          PacketRequest.NewItemDomain core R R'
            (C.coefficient sign (α.terminalExponent hα)).domain := by
    intro R R' hRR' sign α hα h
    unfold rootPrepare at h
    rcases newLabel_union_split C h with h' | h'
    · exact newLabel_newItem ht hl hu hα h'
    · obtain ⟨h1, -, -, -⟩ := hfit R R' hRR'
      exact newItem_of_guardedBase ht hl hu (h1 sign α hα h')
  have hbase : ∀ R R' : PacketRequest m n k b, R.Refines R' → ∀ U : Set (ComplexSpace n),
      PacketRequest.NewItemDomain C (rootPrepare hm T R) (rootPrepare hm T R') U →
        PacketRequest.NewItemDomain core R R' U := by
    intro R R' hRR' U h
    unfold rootPrepare at h
    rcases newItem_union_split C h with h' | h'
    · exact newItem_of_base ht hl hu h'
    · obtain ⟨-, -, h3, -⟩ := hfit R R' hRR'
      exact newItem_of_guardedBase ht hl hu (h3 U h')
  have hreq : ∀ R R' : PacketRequest m n k b, R.Refines R' →
      ∀ U ∈ (rootPrepare hm T R').ordinaryDomainRequirements,
        U ∉ (rootPrepare hm T R).ordinaryDomainRequirements →
          U ∉ R'.ordinaryDomainRequirements → PacketRequest.NewItemDomain core R R' U := by
    intro R R' hRR' U hU hU' hU''
    unfold rootPrepare at hU hU'
    simp only [unionReq, List.mem_append] at hU hU'
    rcases hU with hU | hU
    · exact absurd hU hU''
    · obtain ⟨-, h2, -, -⟩ := hfit R R' hRR'
      exact newItem_of_guardedBase ht hl hu (h2 U hU (fun h => hU' (Or.inr h)) hU'')
  refine ⟨preparationRoomFit_of_itemDomains (rootPrepare hm T)
    (fun R R' h => rootPrepare_mono hm T h) hlabels hreq hbase, ?_⟩
  intro R R' hRR' V W hV hW hWV hcl
  obtain ⟨-, -, -, h4⟩ := hfit R R' hRR'
  obtain ⟨hL, hS⟩ := h4 V W hV hW hWV (fun U hU => hcl U (newItem_of_guardedBase ht hl hu hU))
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨hxA, hxV⟩ := hx
    rw [hlarger R] at hxA
    rw [hlarger R']
    obtain ⟨-, hxD⟩ := hxA
    exact ⟨hV hxV, hL ⟨hxD, hxV⟩⟩
  · obtain ⟨hxA, hxW⟩ := hx
    rw [hsmaller R] at hxA
    rw [hsmaller R']
    obtain ⟨-, hxD⟩ := hxA
    exact ⟨hW hxW, hS ⟨hxD, hxW⟩⟩

end Hilbert16.IndependentDerivatives
