import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NewLabelDomains
import Hilbert16.Blueprint.Pending.TransitionWindowDomainsFinite
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.LeafRoom
import Hilbert16.OwningSymbols.LeafRoomDemand
import Hilbert16.OwningSymbols.Pending.DerivRequests
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.PacketCalculus.RoomCut
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-!
# The demand of a derivative tail fits item by item

Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)}

section DfAux

/-- The pointwise union of two finite lists of ordinary domains per item. -/
private def dfJoin (X Y : ItemDomainLists m n b) : ItemDomainLists m n b where
  transition := fun t => X.transition t ++ Y.transition t
  label := fun x => X.label x ++ Y.label x
  use := fun u => X.use u ++ Y.use u
  transition_nhds := fun t U hU => by
    rcases List.mem_append.mp hU with h | h
    · exact X.transition_nhds t U h
    · exact Y.transition_nhds t U h
  label_nhds := fun x U hU => by
    rcases List.mem_append.mp hU with h | h
    · exact X.label_nhds x U h
    · exact Y.label_nhds x U h
  use_nhds := fun u U hU => by
    rcases List.mem_append.mp hU with h | h
    · exact X.use_nhds u U h
    · exact Y.use_nhds u U h
  transition_open := fun t U hU => by
    rcases List.mem_append.mp hU with h | h
    · exact X.transition_open t U h
    · exact Y.transition_open t U h
  label_open := fun x U hU => by
    rcases List.mem_append.mp hU with h | h
    · exact X.label_open x U h
    · exact Y.label_open x U h
  use_open := fun u U hU => by
    rcases List.mem_append.mp hU with h | h
    · exact X.use_open u U h
    · exact Y.use_open u U h
  transition_budget := fun t B U hB hU => by
    rcases List.mem_append.mp hU with h | h
    · exact List.mem_append_left _ (X.transition_budget t B U hB h)
    · exact List.mem_append_right _ (Y.transition_budget t B U hB h)

/-- Pointwise inclusion of item lists. -/
private def DfLe (X Y : ItemDomainLists m n b) : Prop :=
  (∀ t U, U ∈ X.transition t → U ∈ Y.transition t) ∧
  (∀ x U, U ∈ X.label x → U ∈ Y.label x) ∧
  (∀ u U, U ∈ X.use u → U ∈ Y.use u)

private theorem dfLe_join_left (X Y : ItemDomainLists m n b) : DfLe X (dfJoin X Y) :=
  ⟨fun _ _ h => List.mem_append_left _ h, fun _ _ h => List.mem_append_left _ h,
    fun _ _ h => List.mem_append_left _ h⟩

private theorem dfLe_join_right (X Y : ItemDomainLists m n b) : DfLe Y (dfJoin X Y) :=
  ⟨fun _ _ h => List.mem_append_right _ h, fun _ _ h => List.mem_append_right _ h,
    fun _ _ h => List.mem_append_right _ h⟩

private theorem dfBaseTransition_mono {C : PacketCore Tag F n b} {X Y : ItemDomainLists m n b}
    (h : DfLe X Y) (t : TransitionRequest m) {U : Set (ComplexSpace n)}
    (hU : U ∈ X.baseTransition C t) : U ∈ Y.baseTransition C t := by
  unfold ItemDomainLists.baseTransition at hU ⊢
  rcases List.mem_append.mp hU with hU | hU
  · exact List.mem_append_left _ hU
  · exact List.mem_append_right _ (h.1 t U hU)

private theorem dfBaseLabel_mono {C : PacketCore Tag F n b} {X Y : ItemDomainLists m n b}
    (h : DfLe X Y) (x : Bool × PacketLabel m) {U : Set (ComplexSpace n)}
    (hU : U ∈ X.baseLabel C x) : U ∈ Y.baseLabel C x := by
  unfold ItemDomainLists.baseLabel at hU ⊢
  rcases List.mem_append.mp hU with hU | hU
  · exact List.mem_append_left _ hU
  · exact List.mem_append_right _ (h.2.1 x U hU)

private theorem dfBaseUse_mono {C : PacketCore Tag F n b} {X Y : ItemDomainLists m n b}
    (h : DfLe X Y) (u : PacketDomainUse m) {U : Set (ComplexSpace n)}
    (hU : U ∈ X.baseUse C u) : U ∈ Y.baseUse C u := by
  unfold ItemDomainLists.baseUse at hU ⊢
  rcases List.mem_append.mp hU with hU | hU
  · exact List.mem_append_left _ hU
  · exact List.mem_append_right _ (h.2.2 u U hU)

private theorem dfNewBase_mono {C : PacketCore Tag F n b} {X Y : ItemDomainLists m n b}
    (h : DfLe X Y) {L R : PacketRequest m n k b} {U : Set (ComplexSpace n)}
    (hU : PacketRequest.NewBaseItemDomain C X L R U) :
    PacketRequest.NewBaseItemDomain C Y L R U := by
  rcases hU with ⟨t, ht, hnot, hW⟩ | ⟨x, hx, hnot, hW⟩ | ⟨u, hu, hnot, hW⟩
  · exact Or.inl ⟨t, ht, hnot, dfBaseTransition_mono h t hW⟩
  · exact Or.inr (Or.inl ⟨x, hx, hnot, dfBaseLabel_mono h x hW⟩)
  · exact Or.inr (Or.inr ⟨u, hu, hnot, dfBaseUse_mono h u hW⟩)

section DfUnion

private theorem dfUnion_fit {C : PacketCore Tag F n b} {X₁ X₂ : ItemDomainLists m n b}
    {L R P₁ P₁' P₂ P₂' : PacketRequest m n k b}
    (h₁ : DemandItemFits C X₁ L R P₁ P₁') (h₂ : DemandItemFits C X₂ L R P₂ P₂') :
    DemandItemFits C (dfJoin X₁ X₂) L R (unionReq P₁ P₂) (unionReq P₁' P₂') := by
  obtain ⟨a₁, b₁, c₁, d₁⟩ := h₁
  obtain ⟨a₂, b₂, c₂, d₂⟩ := h₂
  have e₁ := dfLe_join_left X₁ X₂
  have e₂ := dfLe_join_right X₁ X₂
  unfold DemandItemFits
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign α hα hNL
    rcases hNL with ⟨hmem, hnot⟩ | ⟨u, hu, hnot, hs, hl⟩ | ⟨t, ht, hnot, a, ha, hc⟩
    · have hmem' : (sign, α) ∈ P₁'.labels ∪ P₂'.labels := hmem
      have hnot' : (sign, α) ∉ P₁.labels ∪ P₂.labels := hnot
      rcases Finset.mem_union.mp hmem' with h | h
      · have hn : (sign, α) ∉ P₁.labels := fun h' => hnot' (Finset.mem_union_left _ h')
        exact dfNewBase_mono e₁ (a₁ sign α hα (Or.inl ⟨h, hn⟩))
      · have hn : (sign, α) ∉ P₂.labels := fun h' => hnot' (Finset.mem_union_right _ h')
        exact dfNewBase_mono e₂ (a₂ sign α hα (Or.inl ⟨h, hn⟩))
    · have hu' : u ∈ P₁'.domainUses ++ P₂'.domainUses := hu
      have hnot' : u ∉ P₁.domainUses ++ P₂.domainUses := hnot
      rcases List.mem_append.mp hu' with h | h
      · have hn : u ∉ P₁.domainUses := fun h' => hnot' (List.mem_append_left _ h')
        exact dfNewBase_mono e₁ (a₁ sign α hα (Or.inr (Or.inl ⟨u, h, hn, hs, hl⟩)))
      · have hn : u ∉ P₂.domainUses := fun h' => hnot' (List.mem_append_right _ h')
        exact dfNewBase_mono e₂ (a₂ sign α hα (Or.inr (Or.inl ⟨u, h, hn, hs, hl⟩)))
    · have ht' : t ∈ P₁'.transitions ++ P₂'.transitions := ht
      have hnot' : t ∉ P₁.transitions ++ P₂.transitions := hnot
      rcases List.mem_append.mp ht' with h | h
      · have hn : t ∉ P₁.transitions := fun h' => hnot' (List.mem_append_left _ h')
        exact dfNewBase_mono e₁ (a₁ sign α hα (Or.inr (Or.inr ⟨t, h, hn, a, ha, hc⟩)))
      · have hn : t ∉ P₂.transitions := fun h' => hnot' (List.mem_append_right _ h')
        exact dfNewBase_mono e₂ (a₂ sign α hα (Or.inr (Or.inr ⟨t, h, hn, a, ha, hc⟩)))
  · intro U hU hUL hUR
    have hU' : U ∈ P₁'.ordinaryDomainRequirements ++ P₂'.ordinaryDomainRequirements := hU
    have hUL' : U ∉ P₁.ordinaryDomainRequirements ++ P₂.ordinaryDomainRequirements := hUL
    rcases List.mem_append.mp hU' with h | h
    · exact dfNewBase_mono e₁ (b₁ U h (fun h' => hUL' (List.mem_append_left _ h')) hUR)
    · exact dfNewBase_mono e₂ (b₂ U h (fun h' => hUL' (List.mem_append_right _ h')) hUR)
  · intro U hU
    rcases hU with ⟨t, ht, hnot, hW⟩ | ⟨x, hx, hnot, hW⟩ | ⟨u, hu, hnot, hW⟩
    · have ht' : t ∈ P₁'.transitions ++ P₂'.transitions := ht
      have hnot' : t ∉ P₁.transitions ++ P₂.transitions := hnot
      rcases List.mem_append.mp ht' with h | h
      · exact dfNewBase_mono e₁ (c₁ U (Or.inl ⟨t, h, fun h' => hnot' (List.mem_append_left _ h'), hW⟩))
      · exact dfNewBase_mono e₂ (c₂ U (Or.inl ⟨t, h, fun h' => hnot' (List.mem_append_right _ h'), hW⟩))
    · have hx' : x ∈ P₁'.labels ∪ P₂'.labels := hx
      have hnot' : x ∉ P₁.labels ∪ P₂.labels := hnot
      rcases Finset.mem_union.mp hx' with h | h
      · exact dfNewBase_mono e₁ (c₁ U (Or.inr (Or.inl ⟨x, h, fun h' => hnot' (Finset.mem_union_left _ h'), hW⟩)))
      · exact dfNewBase_mono e₂ (c₂ U (Or.inr (Or.inl ⟨x, h, fun h' => hnot' (Finset.mem_union_right _ h'), hW⟩)))
    · have hu' : u ∈ P₁'.domainUses ++ P₂'.domainUses := hu
      have hnot' : u ∉ P₁.domainUses ++ P₂.domainUses := hnot
      rcases List.mem_append.mp hu' with h | h
      · exact dfNewBase_mono e₁ (c₁ U (Or.inr (Or.inr ⟨u, h, fun h' => hnot' (List.mem_append_left _ h'), hW⟩)))
      · exact dfNewBase_mono e₂ (c₂ U (Or.inr (Or.inr ⟨u, h, fun h' => hnot' (List.mem_append_right _ h'), hW⟩)))
  · intro V W hVR hWR hWV hclos
    have hc₁ : ∀ U, PacketRequest.NewBaseItemDomain C X₁ L R U → closure V ⊆ U :=
      fun U hU => hclos U (dfNewBase_mono e₁ hU)
    have hc₂ : ∀ U, PacketRequest.NewBaseItemDomain C X₂ L R U → closure V ⊆ U :=
      fun U hU => hclos U (dfNewBase_mono e₂ hU)
    obtain ⟨A₁L, A₁S⟩ := d₁ V W hVR hWR hWV hc₁
    obtain ⟨A₂L, A₂S⟩ := d₂ V W hVR hWR hWV hc₂
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨⟨h1, h2⟩, hzV⟩ := hz
      exact Set.mem_inter (A₁L ⟨h1, hzV⟩) (A₂L ⟨h2, hzV⟩)
    · obtain ⟨⟨h1, h2⟩, hzW⟩ := hz
      exact Set.mem_inter (A₁S ⟨h1, hzW⟩) (A₂S ⟨h2, hzW⟩)

/-- Folding the unions of a list of parts: the list of parts fits on one combined list. -/
private theorem dfFoldr_fit {C : PacketCore Tag F n b} {α : Type}
    (f : α → PacketRequest m n k b → PacketRequest m n k b)
    (base : PacketRequest m n k b → PacketRequest m n k b)
    (hbase : ∃ X : ItemDomainLists m n b, ∀ L R : PacketRequest m n k b, L.Refines R →
      DemandItemFits C X L R (base L) (base R))
    (hf : ∀ a : α, ∃ X : ItemDomainLists m n b, ∀ L R : PacketRequest m n k b, L.Refines R →
      DemandItemFits C X L R (f a L) (f a R))
    (l : List α) : ∃ X : ItemDomainLists m n b, ∀ L R : PacketRequest m n k b, L.Refines R →
      DemandItemFits C X L R (l.foldr (fun a acc => unionReq (f a L) acc) (base L))
        (l.foldr (fun a acc => unionReq (f a R) acc) (base R)) := by
  induction l with
  | nil =>
    obtain ⟨X, hX⟩ := hbase
    exact ⟨X, fun L R h => hX L R h⟩
  | cons a l ih =>
    obtain ⟨Xa, hXa⟩ := hf a
    obtain ⟨Xl, hXl⟩ := ih
    exact ⟨dfJoin Xa Xl, fun L R h => dfUnion_fit (hXa L R h) (hXl L R h)⟩

end DfUnion

section DfBase

private theorem dfCoeff_nhds {c} (o : OrdinaryCoefficient n b c) :
    o.domain ∈ nhds (fun j => (b j : ℂ)) :=
  o.domain_open.mem_nhds o.contains_germ

private theorem dfLabelTerminal_nhds (C : PacketCore Tag F n b) (x : Bool × PacketLabel m)
    {U : Set (ComplexSpace n)} (hU : U ∈ PacketRequest.labelTerminalDomains C x) :
    U ∈ nhds (fun j => (b j : ℂ)) := by
  unfold PacketRequest.labelTerminalDomains at hU
  split_ifs at hU with hx
  · rw [List.mem_singleton] at hU
    subst hU
    exact dfCoeff_nhds _
  · simp at hU

private theorem dfWindow_mem (C : PacketCore Tag F n b) (t : TransitionRequest m)
    {U : Set (ComplexSpace n)} :
    U ∈ PacketRequest.transitionWindowDomains C t ↔
      ∃ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m) (a : ℝ),
        a < max 0 t.budget + 1 ∧
        ((t.sign = sign ∧ a ∈ C.tree.children sign t.band t.prefixValues ∧
            α = PacketLabel.child t.band t.prefixValues a) ∨
          ∃ j l : Fin m, a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∧
            α = PacketLabel.child j 0 a) ∧
        U = (C.coefficient sign (α.terminalExponent hα)).domain := by
  unfold PacketRequest.transitionWindowDomains
  split_ifs with hfin
  · rw [Finset.mem_toList, Set.Finite.mem_toFinset]
    try rfl
  · exact absurd (PacketRequest.transitionWindowDomains_finite C t) hfin

private theorem dfWindow_nhds (C : PacketCore Tag F n b) (t : TransitionRequest m)
    {U : Set (ComplexSpace n)} (hU : U ∈ PacketRequest.transitionWindowDomains C t) :
    U ∈ nhds (fun j => (b j : ℂ)) := by
  obtain ⟨sign, α, hα, a, -, -, rfl⟩ := (dfWindow_mem C t).mp hU
  exact dfCoeff_nhds _

private theorem dfWindow_mono (C : PacketCore Tag F n b) (t : TransitionRequest m) {B : ℝ}
    (hB : t.budget ≤ B) {U : Set (ComplexSpace n)}
    (hU : U ∈ PacketRequest.transitionWindowDomains C t) :
    U ∈ PacketRequest.transitionWindowDomains C { t with budget := B } := by
  obtain ⟨sign, α, hα, a, ha, hcase, rfl⟩ := (dfWindow_mem C t).mp hU
  refine (dfWindow_mem C { t with budget := B }).mpr ⟨sign, α, hα, a, ?_, hcase, rfl⟩
  have hm : max 0 t.budget ≤ max 0 B := max_le_max (le_refl (0:ℝ)) hB
  show a < max 0 B + 1
  linarith

private theorem dfBaseTransition_nhds (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (t : TransitionRequest m) {U : Set (ComplexSpace n)} (hU : U ∈ X.baseTransition C t) :
    U ∈ nhds (fun j => (b j : ℂ)) := by
  unfold ItemDomainLists.baseTransition at hU
  rcases List.mem_append.mp hU with h | h
  · rcases List.mem_append.mp h with h' | h'
    · exact dfWindow_nhds C t h'
    · exact C.transitionDomains_nhds t U h'
  · exact X.transition_nhds t U h

private theorem dfBaseLabel_nhds (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (x : Bool × PacketLabel m) {U : Set (ComplexSpace n)} (hU : U ∈ X.baseLabel C x) :
    U ∈ nhds (fun j => (b j : ℂ)) := by
  unfold ItemDomainLists.baseLabel at hU
  rcases List.mem_append.mp hU with h | h
  · rcases List.mem_append.mp h with h' | h'
    · exact dfLabelTerminal_nhds C x h'
    · exact C.labelDomains_nhds x U h'
  · exact X.label_nhds x U h

private theorem dfBaseUse_nhds (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (u : PacketDomainUse m) {U : Set (ComplexSpace n)} (hU : U ∈ X.baseUse C u) :
    U ∈ nhds (fun j => (b j : ℂ)) := by
  unfold ItemDomainLists.baseUse at hU
  rcases List.mem_append.mp hU with h | h
  · rcases List.mem_append.mp h with h' | h'
    · exact dfLabelTerminal_nhds C (u.sign, u.label) h'
    · exact C.useDomains_nhds u U h'
  · exact X.use_nhds u U h

private theorem dfBaseTransition_budget (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (t : TransitionRequest m) {B : ℝ} (hB : t.budget ≤ B) {U : Set (ComplexSpace n)}
    (hU : U ∈ X.baseTransition C t) : U ∈ X.baseTransition C { t with budget := B } := by
  unfold ItemDomainLists.baseTransition at hU ⊢
  rcases List.mem_append.mp hU with h | h
  · rcases List.mem_append.mp h with h' | h'
    · exact List.mem_append_left _ (List.mem_append_left _ (dfWindow_mono C t hB h'))
    · exact List.mem_append_left _ (List.mem_append_right _
        (C.transitionDomains_budget t B U hB h'))
  · exact List.mem_append_right _ (X.transition_budget t B U hB h)

private theorem dfTerminal_mem_baseLabel (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (x : Bool × PacketLabel m) {U : Set (ComplexSpace n)}
    (h : U ∈ PacketRequest.labelTerminalDomains C x) : U ∈ X.baseLabel C x := by
  unfold ItemDomainLists.baseLabel
  exact List.mem_append_left _ (List.mem_append_left _ h)

private theorem dfTerminal_mem_baseUse (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (u : PacketDomainUse m) {U : Set (ComplexSpace n)}
    (h : U ∈ PacketRequest.labelTerminalDomains C (u.sign, u.label)) : U ∈ X.baseUse C u := by
  unfold ItemDomainLists.baseUse
  exact List.mem_append_left _ (List.mem_append_left _ h)

private theorem dfTerminal_mem_baseTransition (C : PacketCore Tag F n b)
    (X : ItemDomainLists m n b) (t : TransitionRequest m) {U : Set (ComplexSpace n)}
    (h : U ∈ PacketRequest.transitionWindowDomains C t) : U ∈ X.baseTransition C t := by
  unfold ItemDomainLists.baseTransition
  exact List.mem_append_left _ (List.mem_append_left _ h)

private theorem dfTransitionDomains_mem_baseTransition (C : PacketCore Tag F n b)
    (X : ItemDomainLists m n b) (t : TransitionRequest m) {U : Set (ComplexSpace n)}
    (h : U ∈ C.transitionDomains t) : U ∈ X.baseTransition C t := by
  unfold ItemDomainLists.baseTransition
  exact List.mem_append_left _ (List.mem_append_right _ h)

private theorem dfLabelDomains_mem_baseLabel (C : PacketCore Tag F n b)
    (X : ItemDomainLists m n b) (x : Bool × PacketLabel m) {U : Set (ComplexSpace n)}
    (h : U ∈ C.labelDomains x) : U ∈ X.baseLabel C x := by
  unfold ItemDomainLists.baseLabel
  exact List.mem_append_left _ (List.mem_append_right _ h)

private theorem dfUseDomains_mem_baseUse (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (u : PacketDomainUse m) {U : Set (ComplexSpace n)} (h : U ∈ C.useDomains u) :
    U ∈ X.baseUse C u := by
  unfold ItemDomainLists.baseUse
  exact List.mem_append_left _ (List.mem_append_right _ h)

private theorem dfTerminal_mem (C : PacketCore Tag F n b) (sign : Bool) (α : PacketLabel m)
    (hα : α.1 = Fin.last m) :
    (C.coefficient sign (α.terminalExponent hα)).domain ∈
      PacketRequest.labelTerminalDomains C (sign, α) := by
  unfold PacketRequest.labelTerminalDomains
  split_ifs with h
  · exact List.mem_singleton_self _
  · exact absurd hα h

private theorem dfRoot_not_last (p : Fin m) (π : Space p.val) {x : Bool × PacketLabel m}
    (hα : x.2.1 = Fin.last m) (hx : x.2 = ⟨p.castSucc, π⟩) : False := by
  have h1 : x.2.1.val = p.val := by simp [hx]
  have h2 : x.2.1.val = m := by simp [hα]
  have := p.isLt
  omega

private theorem dfTail_labels_mem (p : Fin m) (π : Space p.val) (R : PacketRequest m n k b)
    (x : Bool × PacketLabel m) :
    x ∈ (tailRequested p π R).labels ↔
      x ∈ R.labels ∨ x = (true, ⟨p.castSucc, π⟩) ∨ x = (false, ⟨p.castSucc, π⟩) := by
  unfold tailRequested
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]

/-- The root part of a tail request fits on the empty lists. -/
private theorem dfTailRequested_fit (C : PacketCore Tag F n b) (p : Fin m) (π : Space p.val)
    {L R : PacketRequest m n k b} :
    DemandItemFits C ItemDomainLists.empty L R (tailRequested p π L) (tailRequested p π R) := by
  unfold DemandItemFits
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign α hα hNL
    rcases hNL with ⟨hmem, hnot⟩ | ⟨u, hu, hnot, hs, hl⟩ | ⟨t, ht, hnot, a, ha, hc⟩
    · rcases (dfTail_labels_mem p π R (sign, α)).mp hmem with hR | hroot | hroot
      · have hL' : (sign, α) ∉ L.labels := fun h' =>
          hnot ((dfTail_labels_mem p π L (sign, α)).mpr (Or.inl h'))
        exact Or.inr (Or.inl ⟨(sign, α), hR, hL',
          dfTerminal_mem_baseLabel C _ (sign, α) (dfTerminal_mem C sign α hα)⟩)
      · exact (dfRoot_not_last p π hα (congrArg Prod.snd hroot)).elim
      · exact (dfRoot_not_last p π hα (congrArg Prod.snd hroot)).elim
    · have huR : u ∈ R.domainUses := hu
      have huL : u ∉ L.domainUses := fun h' => hnot h'
      subst hs
      subst hl
      exact Or.inr (Or.inr ⟨u, huR, huL,
        dfTerminal_mem_baseUse C _ u (dfTerminal_mem C u.sign u.label hα)⟩)
    · have htR : t ∈ R.transitions := ht
      have htL : t ∉ L.transitions := fun h' => hnot h'
      exact Or.inl ⟨t, htR, htL, dfTerminal_mem_baseTransition C _ t
        ((dfWindow_mem C t).mpr ⟨sign, α, hα, a, ha, hc, rfl⟩)⟩
  · intro U hU _ hUR
    exact absurd hU hUR
  · intro U hU
    rcases hU with ⟨t, ht, htL, hUt⟩ | ⟨x, hx, hxL, hUx⟩ | ⟨u, hu, huL, hUu⟩
    · exact Or.inl ⟨t, ht, htL, dfTransitionDomains_mem_baseTransition C _ t hUt⟩
    · rcases (dfTail_labels_mem p π R x).mp hx with hxR | hroot | hroot
      · have hxL' : x ∉ L.labels := fun h' => hxL ((dfTail_labels_mem p π L x).mpr (Or.inl h'))
        exact Or.inr (Or.inl ⟨x, hxR, hxL', dfLabelDomains_mem_baseLabel C _ x hUx⟩)
      · exact absurd ((dfTail_labels_mem p π L x).mpr (Or.inr (Or.inl hroot))) hxL
      · exact absurd ((dfTail_labels_mem p π L x).mpr (Or.inr (Or.inr hroot))) hxL
    · exact Or.inr (Or.inr ⟨u, hu, huL, dfUseDomains_mem_baseUse C _ u hUu⟩)
  · intro V W hVR hWR _ _
    exact ⟨fun z hz => hVR hz.2, fun z hz => hWR hz.2⟩

end DfBase

section DfTransfer

private theorem dfSourcePrefix_mono (T : PacketTree m n b) (s : Bool) (j : Fin m)
    (α : Space j.val) {M M' : ℝ} (hM : M ≤ M') {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation T s j α M).terms) :
    a ∈ (sourcePrefixTruncation T s j α M').terms := by
  have h1 := (sourcePrefixTruncation T s j α M).exact_terms a
  have h2 := (sourcePrefixTruncation T s j α M').exact_terms a
  have hc : (sourcePrefixTruncation T s j α M).cutoff ≤
      (sourcePrefixTruncation T s j α M').cutoff := by
    change max 0 M + 1 ≤ max 0 M' + 1
    have := max_le_max (le_refl (0:ℝ)) hM
    linarith
  exact h2.mpr ⟨(h1.mp ha).1, lt_of_lt_of_le (h1.mp ha).2 hc⟩

private theorem dfTransitionChildUses_mono (W : PacketAtlas Tag F n b) (t : TransitionRequest m)
    {B : ℝ} (hB : t.budget ≤ B) {u : PacketDomainUse m} (hu : u ∈ transitionChildUses W t) :
    u ∈ transitionChildUses W { t with budget := B } := by
  unfold transitionChildUses at hu ⊢
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
  exact List.mem_map.mpr ⟨a,
    Finset.mem_toList.mpr (dfSourcePrefix_mono _ _ _ _ hB (Finset.mem_toList.mp ha)), rfl⟩

private theorem dfDerivSourceChildren_mono (V : PacketAtlas Tag F n b)
    (S : Fin m → PacketAtlas Tag F n b) (p : Fin m) (t : TransitionRequest m) {B : ℝ}
    (hB : t.budget ≤ B) {a : ℝ} (ha : a ∈ derivSourceChildren V S p t) :
    a ∈ derivSourceChildren V S p { t with budget := B } := by
  unfold derivSourceChildren at ha ⊢
  rcases Finset.mem_union.mp ha with h | h
  · exact Finset.mem_union_left _ (dfSourcePrefix_mono _ _ _ _ hB h)
  · obtain ⟨q, hq, h⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, dfSourcePrefix_mono _ _ _ _ hB h⟩)

/-- Item-local generation of a nested request from the items of its input request, with the
budget monotonicity of the generated transitions. -/
structure DfGen (gen : PacketRequest m n k b → PacketRequest m n k b) where
  labL : Bool × PacketLabel m → List (Bool × PacketLabel m)
  labT : TransitionRequest m → List (Bool × PacketLabel m)
  useU : PacketDomainUse m → List (PacketDomainUse m)
  useT : TransitionRequest m → List (PacketDomainUse m)
  trT : TransitionRequest m → List (TransitionRequest m)
  ord : ∀ R, (gen R).ordinary = R.ordinary
  req : ∀ R, (gen R).ordinaryDomainRequirements = R.ordinaryDomainRequirements
  refines : ∀ L R : PacketRequest m n k b, L.Refines R → (gen L).Refines (gen R)
  labGen : ∀ (R : PacketRequest m n k b) y, y ∈ (gen R).labels →
    (∃ x ∈ R.labels, y ∈ labL x) ∨ (∃ t ∈ R.transitions, y ∈ labT t)
  labSubL : ∀ (R : PacketRequest m n k b) x, x ∈ R.labels → ∀ y ∈ labL x, y ∈ (gen R).labels
  labSubT : ∀ (R : PacketRequest m n k b) t, t ∈ R.transitions → ∀ y ∈ labT t, y ∈ (gen R).labels
  useGen : ∀ (R : PacketRequest m n k b) u, u ∈ (gen R).domainUses →
    (∃ u₀ ∈ R.domainUses, u ∈ useU u₀) ∨ (∃ t ∈ R.transitions, u ∈ useT t)
  useSubU : ∀ (R : PacketRequest m n k b) u₀, u₀ ∈ R.domainUses → ∀ u ∈ useU u₀,
    u ∈ (gen R).domainUses
  useSubT : ∀ (R : PacketRequest m n k b) t, t ∈ R.transitions → ∀ u ∈ useT t,
    u ∈ (gen R).domainUses
  trGen : ∀ (R : PacketRequest m n k b) t', t' ∈ (gen R).transitions →
    ∃ t ∈ R.transitions, t' ∈ trT t
  trSub : ∀ (R : PacketRequest m n k b) t, t ∈ R.transitions → ∀ t' ∈ trT t,
    t' ∈ (gen R).transitions
  trB : ∀ (t : TransitionRequest m) (B : ℝ), t.budget ≤ B → ∀ t' ∈ trT t, ∃ B' : ℝ,
    t'.budget ≤ B' ∧ ({ t' with budget := B' } : TransitionRequest m) ∈ trT { t with budget := B }
  labB : ∀ (t : TransitionRequest m) (B : ℝ), t.budget ≤ B → ∀ y ∈ labT t,
    y ∈ labT { t with budget := B }
  useB : ∀ (t : TransitionRequest m) (B : ℝ), t.budget ≤ B → ∀ u ∈ useT t,
    u ∈ useT { t with budget := B }

section DfLiftLemmas
variable (C : PacketCore Tag F n b)

private theorem dfBaseTransition_of_transition {Y : ItemDomainLists m n b} {t : TransitionRequest m}
    {U : Set (ComplexSpace n)} (h : U ∈ Y.transition t) : U ∈ Y.baseTransition C t := by
  unfold ItemDomainLists.baseTransition
  exact List.mem_append_right _ h

private theorem dfBaseLabel_of_label {Y : ItemDomainLists m n b} {x : Bool × PacketLabel m}
    {U : Set (ComplexSpace n)} (h : U ∈ Y.label x) : U ∈ Y.baseLabel C x := by
  unfold ItemDomainLists.baseLabel
  exact List.mem_append_right _ h

private theorem dfBaseUse_of_use {Y : ItemDomainLists m n b} {u : PacketDomainUse m}
    {U : Set (ComplexSpace n)} (h : U ∈ Y.use u) : U ∈ Y.baseUse C u := by
  unfold ItemDomainLists.baseUse
  exact List.mem_append_right _ h

end DfLiftLemmas

/-- The lists of a nested demand, lifted to the items of its input request through `G`. -/
private def dfLift (C : PacketCore Tag F n b) {gen : PacketRequest m n k b → PacketRequest m n k b}
    (G : DfGen gen) (X : ItemDomainLists m n b) : ItemDomainLists m n b where
  transition := fun t => (G.trT t).flatMap (fun t' => X.baseTransition C t') ++
    (G.labT t).flatMap (fun y => X.baseLabel C y) ++ (G.useT t).flatMap (fun u => X.baseUse C u)
  label := fun x => (G.labL x).flatMap (fun y => X.baseLabel C y)
  use := fun u => (G.useU u).flatMap (fun u' => X.baseUse C u')
  transition_nhds := fun t U hU => by
    rcases List.mem_append.mp hU with h | h
    · rcases List.mem_append.mp h with h' | h'
      · obtain ⟨t', -, h''⟩ := List.mem_flatMap.mp h'
        exact dfBaseTransition_nhds C X t' h''
      · obtain ⟨y, -, h''⟩ := List.mem_flatMap.mp h'
        exact dfBaseLabel_nhds C X y h''
    · obtain ⟨u, -, h'⟩ := List.mem_flatMap.mp h
      exact dfBaseUse_nhds C X u h'
  label_nhds := fun x U hU => by
    obtain ⟨y, -, h⟩ := List.mem_flatMap.mp hU
    exact dfBaseLabel_nhds C X y h
  use_nhds := fun u U hU => by
    obtain ⟨u', -, h⟩ := List.mem_flatMap.mp hU
    exact dfBaseUse_nhds C X u' h
  transition_open := fun t U hU => by
    rcases List.mem_append.mp hU with h | h
    · rcases List.mem_append.mp h with h' | h'
      · obtain ⟨t', -, h''⟩ := List.mem_flatMap.mp h'
        exact ItemDomainLists.baseTransition_open C X t' U h''
      · obtain ⟨y, -, h''⟩ := List.mem_flatMap.mp h'
        exact ItemDomainLists.baseLabel_open C X y U h''
    · obtain ⟨u, -, h'⟩ := List.mem_flatMap.mp h
      exact ItemDomainLists.baseUse_open C X u U h'
  label_open := fun x U hU => by
    obtain ⟨y, -, h⟩ := List.mem_flatMap.mp hU
    exact ItemDomainLists.baseLabel_open C X y U h
  use_open := fun u U hU => by
    obtain ⟨u', -, h⟩ := List.mem_flatMap.mp hU
    exact ItemDomainLists.baseUse_open C X u' U h
  transition_budget := fun t B U hB hU => by
    rcases List.mem_append.mp hU with h | h
    · rcases List.mem_append.mp h with h' | h'
      · obtain ⟨t', ht', hU'⟩ := List.mem_flatMap.mp h'
        obtain ⟨B', hB', hmem⟩ := G.trB t B hB t' ht'
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨_, hmem, dfBaseTransition_budget C X t' hB' hU'⟩))
      · obtain ⟨y, hy, hU'⟩ := List.mem_flatMap.mp h'
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨y, G.labB t B hB y hy, hU'⟩))
    · obtain ⟨u, hu, hU'⟩ := List.mem_flatMap.mp h
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, G.useB t B hB u hu, hU'⟩)

private theorem dfLift_trans_of_trans (C : PacketCore Tag F n b) {gen : PacketRequest m n k b → PacketRequest m n k b}
    (G : DfGen gen) (X : ItemDomainLists m n b) {t t' : TransitionRequest m}
    (ht : t' ∈ G.trT t) {U : Set (ComplexSpace n)} (hU : U ∈ X.baseTransition C t') :
    U ∈ (dfLift C G X).transition t :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t', ht, hU⟩))

private theorem dfLift_trans_of_label (C : PacketCore Tag F n b) {gen : PacketRequest m n k b → PacketRequest m n k b}
    (G : DfGen gen) (X : ItemDomainLists m n b) {t : TransitionRequest m} {y : Bool × PacketLabel m}
    (hy : y ∈ G.labT t) {U : Set (ComplexSpace n)} (hU : U ∈ X.baseLabel C y) :
    U ∈ (dfLift C G X).transition t :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨y, hy, hU⟩))

private theorem dfLift_trans_of_use (C : PacketCore Tag F n b) {gen : PacketRequest m n k b → PacketRequest m n k b}
    (G : DfGen gen) (X : ItemDomainLists m n b) {t : TransitionRequest m} {u : PacketDomainUse m}
    (hu : u ∈ G.useT t) {U : Set (ComplexSpace n)} (hU : U ∈ X.baseUse C u) :
    U ∈ (dfLift C G X).transition t :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, hU⟩)

private theorem dfLift_label_mem (C : PacketCore Tag F n b) {gen : PacketRequest m n k b → PacketRequest m n k b}
    (G : DfGen gen) (X : ItemDomainLists m n b) {x : Bool × PacketLabel m} {y : Bool × PacketLabel m}
    (hy : y ∈ G.labL x) {U : Set (ComplexSpace n)} (hU : U ∈ X.baseLabel C y) :
    U ∈ (dfLift C G X).label x :=
  List.mem_flatMap.mpr ⟨y, hy, hU⟩

private theorem dfLift_use_mem (C : PacketCore Tag F n b) {gen : PacketRequest m n k b → PacketRequest m n k b}
    (G : DfGen gen) (X : ItemDomainLists m n b) {u₀ : PacketDomainUse m} {u' : PacketDomainUse m}
    (hu' : u' ∈ G.useU u₀) {U : Set (ComplexSpace n)} (hU : U ∈ X.baseUse C u') :
    U ∈ (dfLift C G X).use u₀ :=
  List.mem_flatMap.mpr ⟨u', hu', hU⟩

private theorem dfLift_newBase (C : PacketCore Tag F n b) {gen : PacketRequest m n k b → PacketRequest m n k b}
    (G : DfGen gen) (X : ItemDomainLists m n b) {L R : PacketRequest m n k b}
    {U : Set (ComplexSpace n)}
    (h : PacketRequest.NewBaseItemDomain C X (gen L) (gen R) U) :
    PacketRequest.NewBaseItemDomain C (dfLift C G X) L R U := by
  rcases h with ⟨t', ht', hnot, hW⟩ | ⟨y, hy, hnot, hW⟩ | ⟨u', hu', hnot, hW⟩
  · obtain ⟨t, ht, hmem⟩ := G.trGen R t' ht'
    have htL : t ∉ L.transitions := fun h' => hnot (G.trSub L t h' t' hmem)
    exact Or.inl ⟨t, ht, htL, dfBaseTransition_of_transition C
      (dfLift_trans_of_trans C G X hmem hW)⟩
  · rcases G.labGen R y hy with ⟨x, hx, hyx⟩ | ⟨t, ht, hyt⟩
    · have hxL : x ∉ L.labels := fun h' => hnot (G.labSubL L x h' y hyx)
      exact Or.inr (Or.inl ⟨x, hx, hxL, dfBaseLabel_of_label C (dfLift_label_mem C G X hyx hW)⟩)
    · have htL : t ∉ L.transitions := fun h' => hnot (G.labSubT L t h' y hyt)
      exact Or.inl ⟨t, ht, htL, dfBaseTransition_of_transition C
        (dfLift_trans_of_label C G X hyt hW)⟩
  · rcases G.useGen R u' hu' with ⟨u₀, hu₀, hmem⟩ | ⟨t, ht, hmem⟩
    · have hu₀L : u₀ ∉ L.domainUses := fun h' => hnot (G.useSubU L u₀ h' u' hmem)
      exact Or.inr (Or.inr ⟨u₀, hu₀, hu₀L, dfBaseUse_of_use C
        (dfLift_use_mem C G X hmem hW)⟩)
    · have htL : t ∉ L.transitions := fun h' => hnot (G.useSubT L t h' u' hmem)
      exact Or.inl ⟨t, ht, htL, dfBaseTransition_of_transition C
        (dfLift_trans_of_use C G X hmem hW)⟩

/-- The nested demand fits item by item on the lifted lists, for the items of the outer requests. -/
private theorem dfTransfer (C : PacketCore Tag F n b) {gen : PacketRequest m n k b → PacketRequest m n k b}
    (G : DfGen gen) {Q Qn : PacketRequest m n k b → Prop}
    (pref : ∀ R, Q R → Qn (gen R)) (N : ∀ R : PacketRequest m n k b, Qn R → PacketRequest m n k b)
    (hN : ∃ X' : ItemDomainLists m n b, ∀ (L' R' : PacketRequest m n k b) (hL' : Qn L') (hR' : Qn R'),
      L'.Refines R' → DemandItemFits C X' L' R' (N L' hL') (N R' hR')) :
    ∃ X : ItemDomainLists m n b, ∀ (L R : PacketRequest m n k b) (hL : Q L) (hR : Q R),
      L.Refines R → DemandItemFits C X L R (N (gen L) (pref L hL)) (N (gen R) (pref R hR)) := by
  obtain ⟨X', hX'⟩ := hN
  refine ⟨dfLift C G X', fun L R hL hR hLR => ?_⟩
  obtain ⟨k₁, k₂, k₃, k₄⟩ := hX' (gen L) (gen R) (pref L hL) (pref R hR) (G.refines L R hLR)
  unfold DemandItemFits
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign α hα hNL
    exact dfLift_newBase C G X' (k₁ sign α hα hNL)
  · intro U hU hUL hUR
    have hUR' : U ∉ (gen R).ordinaryDomainRequirements := by
      rw [G.req R]; exact hUR
    exact dfLift_newBase C G X' (k₂ U hU hUL hUR')
  · intro U hU
    exact dfLift_newBase C G X' (k₃ U hU)
  · intro V W hVR hWR hWV hclos
    have hVR' : V ⊆ (gen R).ordinary.larger := by rw [G.ord R]; exact hVR
    have hWR' : W ⊆ (gen R).ordinary.smaller := by rw [G.ord R]; exact hWR
    exact k₄ V W hVR' hWR' hWV (fun U hU => hclos U (dfLift_newBase C G X' hU))

end DfTransfer

section DfInstances

private theorem dfLowBudget_mono {M M' : ℝ} (h : M ≤ M') (lo : ℝ) :
    lowBudget M lo ≤ lowBudget M' lo := by
  unfold lowBudget
  have := max_le_max (le_refl (0:ℝ)) h
  linarith

private theorem dfSlotWords_mono (slot : ComplexDerivativeSlot (n + k))
    {D D' : Finset (List (ComplexDerivativeSlot (n + k)))} (h : D ⊆ D') :
    slotWords slot D ⊆ slotWords slot D' := by
  unfold slotWords
  exact Finset.union_subset_union h (Finset.image_subset_image h)

variable (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (p : Fin m)
  (π : Space p.val)

private theorem dfTail_labGen (slot : ComplexDerivativeSlot (n + k)) (R : PacketRequest m n k b)
    (y : Bool × PacketLabel m) (hy : y ∈ (derivTailRequest V S p π slot R).labels) :
    (∃ x ∈ R.labels, y ∈ x :: derivTailFiberLabels V S p π x) ∨
      (∃ t ∈ R.transitions, y ∈ (derivTailTransitions V S p π t).flatMap derivTransitionParentLabels) := by
  rcases Finset.mem_union.mp hy with original | transition
  · rcases Finset.mem_union.mp original with listed | fiber
    · exact Or.inl ⟨y, listed, List.mem_cons_self⟩
    · obtain ⟨x, hx, source⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp fiber)
      exact Or.inl ⟨x, Finset.mem_toList.mp hx, List.mem_cons_of_mem _ source⟩
  · obtain ⟨t, ht, source⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp transition)
    exact Or.inr ⟨t, ht, source⟩

end DfInstances

section DfTailGen

open Hilbert16.PacketCalculus (childLowerBound)

variable (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (p : Fin m)
  (π : Space p.val)

/-- The fiber uses of one use of a tail request (the uses of the tail request's own fiber). -/
private def dfTailUseFiber (u : PacketDomainUse m) : List (PacketDomainUse m) :=
  match u.backgroundNode with
  | none => (derivTailFiberLabels V S p π (u.sign, u.label)).map fun x => { u with label := x.2 }
  | some _ => []

private theorem dfTail_labSubL (slot : ComplexDerivativeSlot (n + k)) (R : PacketRequest m n k b)
    (x : Bool × PacketLabel m) (hx : x ∈ R.labels) (y : Bool × PacketLabel m)
    (hy : y ∈ x :: derivTailFiberLabels V S p π x) :
    y ∈ (derivTailRequest V S p π slot R).labels := by
  rcases List.mem_cons.mp hy with rfl | hy'
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr hx, hy'⟩)))

private theorem dfTail_labSubT (slot : ComplexDerivativeSlot (n + k)) (R : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (y : Bool × PacketLabel m)
    (hy : y ∈ (derivTailTransitions V S p π t).flatMap derivTransitionParentLabels) :
    y ∈ (derivTailRequest V S p π slot R).labels :=
  Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t, ht, hy⟩))

private theorem dfTail_useGen (slot : ComplexDerivativeSlot (n + k)) (R : PacketRequest m n k b)
    (u : PacketDomainUse m) (hu : u ∈ (derivTailRequest V S p π slot R).domainUses) :
    (∃ u₀ ∈ R.domainUses, u ∈ u₀ :: dfTailUseFiber V S p π u₀) ∨
      (∃ t ∈ R.transitions, u ∈ (derivTailTransitions V S p π t).flatMap (transitionChildUses V) ++
        (derivSourceChildren V S p t).toList.map fun a =>
          (⟨t.sign, ⟨nextLevel t.band, Fin.snoc t.prefixValues a⟩, none, t.band, .fringe⟩ :
            PacketDomainUse m)) := by
  have hu' : u ∈ ((R.domainUses ++ R.domainUses.flatMap (dfTailUseFiber V S p π)) ++
      R.transitions.flatMap (fun t => (derivTailTransitions V S p π t).flatMap (transitionChildUses V))) ++
      derivChildUses V S p R := hu
  rcases List.mem_append.mp hu' with h | hD
  · rcases List.mem_append.mp h with h | hC
    · rcases List.mem_append.mp h with hA | hB
      · exact Or.inl ⟨u, hA, List.mem_cons_self⟩
      · obtain ⟨u₀, hu₀, hu₁⟩ := List.mem_flatMap.mp hB
        exact Or.inl ⟨u₀, hu₀, List.mem_cons_of_mem _ hu₁⟩
    · obtain ⟨t, ht, hut⟩ := List.mem_flatMap.mp hC
      exact Or.inr ⟨t, ht, List.mem_append_left _ hut⟩
  · obtain ⟨t, ht, hut⟩ := List.mem_flatMap.mp hD
    exact Or.inr ⟨t, ht, List.mem_append_right _ hut⟩

private theorem dfTail_useSubU (slot : ComplexDerivativeSlot (n + k)) (R : PacketRequest m n k b)
    (u₀ : PacketDomainUse m) (hu₀ : u₀ ∈ R.domainUses) (u : PacketDomainUse m)
    (hu : u ∈ u₀ :: dfTailUseFiber V S p π u₀) :
    u ∈ (derivTailRequest V S p π slot R).domainUses := by
  rcases List.mem_cons.mp hu with rfl | hu'
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hu₀))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨u₀, hu₀, hu'⟩)))

private theorem dfTail_useSubT (slot : ComplexDerivativeSlot (n + k)) (R : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (u : PacketDomainUse m)
    (hu : u ∈ (derivTailTransitions V S p π t).flatMap (transitionChildUses V) ++
        (derivSourceChildren V S p t).toList.map fun a =>
          (⟨t.sign, ⟨nextLevel t.band, Fin.snoc t.prefixValues a⟩, none, t.band, .fringe⟩ :
            PacketDomainUse m)) :
    u ∈ (derivTailRequest V S p π slot R).domainUses := by
  rcases List.mem_append.mp hu with h | h
  · exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨t, ht, h⟩))
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, h⟩)

private theorem dfTail_trGen (slot : ComplexDerivativeSlot (n + k)) (R : PacketRequest m n k b)
    (t' : TransitionRequest m) (ht' : t' ∈ (derivTailRequest V S p π slot R).transitions) :
    ∃ t ∈ R.transitions, t' ∈ derivTailTransitions V S p π t := by
  obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp ht'
  exact ⟨t, ht, h⟩

private theorem dfTail_trSub (slot : ComplexDerivativeSlot (n + k)) (R : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (t' : TransitionRequest m)
    (h' : t' ∈ derivTailTransitions V S p π t) :
    t' ∈ (derivTailRequest V S p π slot R).transitions :=
  List.mem_flatMap.mpr ⟨t, ht, h'⟩

private theorem dfTail_trB (t : TransitionRequest m) (B : ℝ) (hB : t.budget ≤ B)
    (t' : TransitionRequest m) (ht' : t' ∈ derivTailTransitions V S p π t) :
    ∃ B' : ℝ, t'.budget ≤ B' ∧
      ({ t' with budget := B' } : TransitionRequest m) ∈ derivTailTransitions V S p π { t with budget := B } := by
  unfold derivTailTransitions at ht' ⊢
  rcases List.mem_cons.mp ht' with rfl | ht''
  · exact ⟨lowBudget B (childLowerBound (S t.band).tree t.sign t.band 0),
      dfLowBudget_mono hB _, List.mem_cons_self⟩
  · obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.mp ht''
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hq'
    exact ⟨lowBudget B (childLowerBound (S q).tree t.sign t.band pr.2),
      dfLowBudget_mono hB _, List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨q, hq, List.mem_map.mpr ⟨pr, hpr, rfl⟩⟩)⟩

private theorem dfTail_labB (t : TransitionRequest m) (B : ℝ) (hB : t.budget ≤ B)
    (y : Bool × PacketLabel m)
    (hy : y ∈ (derivTailTransitions V S p π t).flatMap derivTransitionParentLabels) :
    y ∈ (derivTailTransitions V S p π { t with budget := B }).flatMap derivTransitionParentLabels := by
  obtain ⟨t', ht', parent⟩ := List.mem_flatMap.mp hy
  obtain ⟨B', _, hmem⟩ := dfTail_trB V S p π t B hB t' ht'
  exact List.mem_flatMap.mpr ⟨{ t' with budget := B' }, hmem, parent⟩

private theorem dfTail_useB (t : TransitionRequest m) (B : ℝ) (hB : t.budget ≤ B)
    (u : PacketDomainUse m)
    (hu : u ∈ (derivTailTransitions V S p π t).flatMap (transitionChildUses V) ++
        (derivSourceChildren V S p t).toList.map fun a =>
          (⟨t.sign, ⟨nextLevel t.band, Fin.snoc t.prefixValues a⟩, none, t.band, .fringe⟩ :
            PacketDomainUse m)) :
    u ∈ (derivTailTransitions V S p π { t with budget := B }).flatMap (transitionChildUses V) ++
        (derivSourceChildren V S p { t with budget := B }).toList.map fun a =>
          (⟨t.sign, ⟨nextLevel t.band, Fin.snoc t.prefixValues a⟩, none, t.band, .fringe⟩ :
            PacketDomainUse m) := by
  rcases List.mem_append.mp hu with hu | hu
  · obtain ⟨t', ht', hu'⟩ := List.mem_flatMap.mp hu
    obtain ⟨B', hB', hmem⟩ := dfTail_trB V S p π t B hB t' ht'
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hmem,
      dfTransitionChildUses_mono V t' hB' hu'⟩)
  · obtain ⟨a, ha, hua⟩ := List.mem_map.mp hu
    exact List.mem_append_right _ (List.mem_map.mpr ⟨a,
      Finset.mem_toList.mpr (dfDerivSourceChildren_mono V S p t hB (Finset.mem_toList.mp ha)), hua⟩)

private theorem dfTail_refines (slot : ComplexDerivativeSlot (n + k)) (L R : PacketRequest m n k b)
    (h : L.Refines R) :
    (derivTailRequest V S p π slot L).Refines (derivTailRequest V S p π slot R) := by
  obtain ⟨hLab, hJ, hD, hU, hSide, hEps, hTr, hNorm, hJet, hTay, hBack, hSm, hLg, hReq⟩ := h
  refine ⟨?_, hJ, dfSlotWords_mono slot hD, ?_, hSide, hEps, ?_, hNorm, hJet, hTay, hBack, hSm, hLg, hReq⟩
  · intro y hy
    rcases dfTail_labGen V S p π slot L y hy with ⟨x, hx, hyx⟩ | ⟨t, ht, hyt⟩
    · exact dfTail_labSubL V S p π slot R x (hLab hx) y hyx
    · exact dfTail_labSubT V S p π slot R t (hTr t ht) y hyt
  · intro u hu
    rcases dfTail_useGen V S p π slot L u hu with ⟨u₀, hu₀, hu'⟩ | ⟨t, ht, hut⟩
    · exact dfTail_useSubU V S p π slot R u₀ (hU u₀ hu₀) u hu'
    · exact dfTail_useSubT V S p π slot R t (hTr t ht) u hut
  · intro t ht'
    obtain ⟨t₀, ht₀, h₀⟩ := dfTail_trGen V S p π slot L t ht'
    exact dfTail_trSub V S p π slot R t₀ (hTr t₀ ht₀) t h₀

/-- The generation data of the derivative tail request. -/
private def dfTailGen (slot : ComplexDerivativeSlot (n + k)) :
    DfGen (fun R => derivTailRequest V S p π slot R) where
  labL := fun x => x :: derivTailFiberLabels V S p π x
  labT := fun t => (derivTailTransitions V S p π t).flatMap derivTransitionParentLabels
  useU := fun u => u :: dfTailUseFiber V S p π u
  useT := fun t => (derivTailTransitions V S p π t).flatMap (transitionChildUses V) ++
    (derivSourceChildren V S p t).toList.map fun a =>
      (⟨t.sign, ⟨nextLevel t.band, Fin.snoc t.prefixValues a⟩, none, t.band, .fringe⟩ :
        PacketDomainUse m)
  trT := fun t => derivTailTransitions V S p π t
  ord := fun _ => rfl
  req := fun _ => rfl
  refines := fun L R h => dfTail_refines V S p π slot L R h
  labGen := fun R y hy => dfTail_labGen V S p π slot R y hy
  labSubL := fun R x hx y hy => dfTail_labSubL V S p π slot R x hx y hy
  labSubT := fun R t ht y hy => dfTail_labSubT V S p π slot R t ht y hy
  useGen := fun R u hu => dfTail_useGen V S p π slot R u hu
  useSubU := fun R u₀ h u hu => dfTail_useSubU V S p π slot R u₀ h u hu
  useSubT := fun R t h u hu => dfTail_useSubT V S p π slot R t h u hu
  trGen := fun R t' h => dfTail_trGen V S p π slot R t' h
  trSub := fun R t h t' h' => dfTail_trSub V S p π slot R t h t' h'
  trB := fun t B hB t' h => dfTail_trB V S p π t B hB t' h
  labB := fun t B hB y hy => dfTail_labB V S p π t B hB y hy
  useB := fun t B hB u hu => dfTail_useB V S p π t B hB u hu

end DfTailGen

section DfSymGen

open Hilbert16.PacketCalculus (childLowerBound)

variable (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (p : Fin m)
  (π : Space p.val) (q : Fin m)

/-- The fiber uses of one use of a symbol request. -/
private def dfSymUseFiber (u : PacketDomainUse m) : List (PacketDomainUse m) :=
  match u.backgroundNode with
  | none => (derivSymbolFiberLabels V S p π q (u.sign, u.label)).map fun x => { u with label := x.2 }
  | some _ => []

private theorem dfSym_labGen (R : PacketRequest m n k b) (y : Bool × PacketLabel m)
    (hy : y ∈ (derivSymbolRequest V S p π q R).labels) :
    (∃ x ∈ R.labels, y ∈ derivSymbolFiberLabels V S p π q x) ∨
      (∃ t ∈ R.transitions, y ∈ (derivSymbolTransitions V S p π q t).flatMap derivTransitionParentLabels) := by
  have hy' : y ∈ (R.labels.toList.flatMap (derivSymbolFiberLabels V S p π q)).toFinset ∪
      (R.transitions.flatMap fun t =>
        (derivSymbolTransitions V S p π q t).flatMap derivTransitionParentLabels).toFinset := hy
  rcases Finset.mem_union.mp hy' with h | h
  · obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
    exact Or.inl ⟨x, Finset.mem_toList.mp hx, hyx⟩
  · obtain ⟨t, ht, hyt⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
    exact Or.inr ⟨t, ht, hyt⟩

private theorem dfSym_labSubL (R : PacketRequest m n k b) (x : Bool × PacketLabel m)
    (hx : x ∈ R.labels) (y : Bool × PacketLabel m) (hy : y ∈ derivSymbolFiberLabels V S p π q x) :
    y ∈ (derivSymbolRequest V S p π q R).labels :=
  Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr hx, hy⟩))

private theorem dfSym_labSubT (R : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ R.transitions) (y : Bool × PacketLabel m)
    (hy : y ∈ (derivSymbolTransitions V S p π q t).flatMap derivTransitionParentLabels) :
    y ∈ (derivSymbolRequest V S p π q R).labels :=
  Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t, ht, hy⟩))

private theorem dfSym_useGen (R : PacketRequest m n k b) (u : PacketDomainUse m)
    (hu : u ∈ (derivSymbolRequest V S p π q R).domainUses) :
    (∃ u₀ ∈ R.domainUses, u ∈ dfSymUseFiber V S p π q u₀) ∨
      (∃ t ∈ R.transitions, u ∈ (derivSymbolTransitions V S p π q t).flatMap (transitionChildUses (S q))) := by
  have hu' : u ∈ (R.domainUses.flatMap (dfSymUseFiber V S p π q)) ++
      R.transitions.flatMap (fun t => (derivSymbolTransitions V S p π q t).flatMap
        (transitionChildUses (S q))) := hu
  rcases List.mem_append.mp hu' with h | h
  · obtain ⟨u₀, hu₀, hu₁⟩ := List.mem_flatMap.mp h
    exact Or.inl ⟨u₀, hu₀, hu₁⟩
  · obtain ⟨t, ht, hut⟩ := List.mem_flatMap.mp h
    exact Or.inr ⟨t, ht, hut⟩

private theorem dfSym_useSubU (R : PacketRequest m n k b) (u₀ : PacketDomainUse m)
    (hu₀ : u₀ ∈ R.domainUses) (u : PacketDomainUse m) (hu : u ∈ dfSymUseFiber V S p π q u₀) :
    u ∈ (derivSymbolRequest V S p π q R).domainUses :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨u₀, hu₀, hu⟩)

private theorem dfSym_useSubT (R : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ R.transitions) (u : PacketDomainUse m)
    (hu : u ∈ (derivSymbolTransitions V S p π q t).flatMap (transitionChildUses (S q))) :
    u ∈ (derivSymbolRequest V S p π q R).domainUses :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, hu⟩)

private theorem dfSym_trGen (R : PacketRequest m n k b) (t' : TransitionRequest m)
    (ht' : t' ∈ (derivSymbolRequest V S p π q R).transitions) :
    ∃ t ∈ R.transitions, t' ∈ derivSymbolTransitions V S p π q t := by
  obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp ht'
  exact ⟨t, ht, h⟩

private theorem dfSym_trSub (R : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ R.transitions) (t' : TransitionRequest m)
    (h' : t' ∈ derivSymbolTransitions V S p π q t) :
    t' ∈ (derivSymbolRequest V S p π q R).transitions :=
  List.mem_flatMap.mpr ⟨t, ht, h'⟩

private theorem dfSym_trB (t : TransitionRequest m) (B : ℝ) (hB : t.budget ≤ B)
    (t' : TransitionRequest m) (ht' : t' ∈ derivSymbolTransitions V S p π q t) :
    ∃ B' : ℝ, t'.budget ≤ B' ∧
      ({ t' with budget := B' } : TransitionRequest m) ∈
        derivSymbolTransitions V S p π q { t with budget := B } := by
  unfold derivSymbolTransitions at ht' ⊢
  rcases List.mem_append.mp ht' with h | h
  · by_cases hq : q = t.band
    · rw [if_pos hq] at h
      rw [List.mem_singleton] at h
      subst h
      refine ⟨lowBudget B (childLowerBound V.tree t.sign t.band t.prefixValues),
        dfLowBudget_mono hB _, List.mem_append_left _ ?_⟩
      rw [if_pos (show q = ({ t with budget := B } : TransitionRequest m).band from hq)]
      exact List.mem_singleton_self _
    · rw [if_neg hq] at h
      exact absurd h (by simp)
  · by_cases hq : q < t.band
    · rw [if_pos hq] at h
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp h
      refine ⟨lowBudget B (childLowerBound V.tree t.sign t.band pr.1),
        dfLowBudget_mono hB _, List.mem_append_right _ ?_⟩
      rw [if_pos (show q < ({ t with budget := B } : TransitionRequest m).band from hq)]
      exact List.mem_map.mpr ⟨pr, hpr, rfl⟩
    · rw [if_neg hq] at h
      exact absurd h (by simp)

private theorem dfSym_labB (t : TransitionRequest m) (B : ℝ) (hB : t.budget ≤ B)
    (y : Bool × PacketLabel m)
    (hy : y ∈ (derivSymbolTransitions V S p π q t).flatMap derivTransitionParentLabels) :
    y ∈ (derivSymbolTransitions V S p π q { t with budget := B }).flatMap derivTransitionParentLabels := by
  obtain ⟨t', ht', hy'⟩ := List.mem_flatMap.mp hy
  obtain ⟨B', _, hmem⟩ := dfSym_trB V S p π q t B hB t' ht'
  exact List.mem_flatMap.mpr ⟨{ t' with budget := B' }, hmem, hy'⟩

private theorem dfSym_useB (t : TransitionRequest m) (B : ℝ) (hB : t.budget ≤ B)
    (u : PacketDomainUse m)
    (hu : u ∈ (derivSymbolTransitions V S p π q t).flatMap (transitionChildUses (S q))) :
    u ∈ (derivSymbolTransitions V S p π q { t with budget := B }).flatMap (transitionChildUses (S q)) := by
  obtain ⟨t', ht', hu'⟩ := List.mem_flatMap.mp hu
  obtain ⟨B', hB', hmem⟩ := dfSym_trB V S p π q t B hB t' ht'
  exact List.mem_flatMap.mpr ⟨_, hmem, dfTransitionChildUses_mono (S q) t' hB' hu'⟩

private theorem dfSym_refines (L R : PacketRequest m n k b) (h : L.Refines R) :
    (derivSymbolRequest V S p π q L).Refines (derivSymbolRequest V S p π q R) := by
  obtain ⟨hLab, hJ, hD, hU, hSide, hEps, hTr, hNorm, hJet, hTay, hBack, hSm, hLg, hReq⟩ := h
  refine ⟨?_, hJ, hD, ?_, hSide, hEps, ?_, hNorm, hJet, hTay, hBack, hSm, hLg, hReq⟩
  · intro y hy
    rcases dfSym_labGen V S p π q L y hy with ⟨x, hx, hyx⟩ | ⟨t, ht, hyt⟩
    · exact dfSym_labSubL V S p π q R x (hLab hx) y hyx
    · exact dfSym_labSubT V S p π q R t (hTr t ht) y hyt
  · intro u hu
    rcases dfSym_useGen V S p π q L u hu with ⟨u₀, hu₀, hu'⟩ | ⟨t, ht, hut⟩
    · exact dfSym_useSubU V S p π q R u₀ (hU u₀ hu₀) u hu'
    · exact dfSym_useSubT V S p π q R t (hTr t ht) u hut
  · intro t ht'
    obtain ⟨t₀, ht₀, h₀⟩ := dfSym_trGen V S p π q L t ht'
    exact dfSym_trSub V S p π q R t₀ (hTr t₀ ht₀) t h₀

/-- The generation data of the symbol request at band `q`. -/
private def dfSymGen : DfGen (fun R => derivSymbolRequest V S p π q R) where
  labL := fun x => derivSymbolFiberLabels V S p π q x
  labT := fun t => (derivSymbolTransitions V S p π q t).flatMap derivTransitionParentLabels
  useU := fun u => dfSymUseFiber V S p π q u
  useT := fun t => (derivSymbolTransitions V S p π q t).flatMap (transitionChildUses (S q))
  trT := fun t => derivSymbolTransitions V S p π q t
  ord := fun _ => rfl
  req := fun _ => rfl
  refines := fun L R h => dfSym_refines V S p π q L R h
  labGen := fun R y hy => dfSym_labGen V S p π q R y hy
  labSubL := fun R x hx y hy => dfSym_labSubL V S p π q R x hx y hy
  labSubT := fun R t ht y hy => dfSym_labSubT V S p π q R t ht y hy
  useGen := fun R u hu => dfSym_useGen V S p π q R u hu
  useSubU := fun R u₀ h u hu => dfSym_useSubU V S p π q R u₀ h u hu
  useSubT := fun R t h u hu => dfSym_useSubT V S p π q R t h u hu
  trGen := fun R t' h => dfSym_trGen V S p π q R t' h
  trSub := fun R t h t' h' => dfSym_trSub V S p π q R t h t' h'
  trB := fun t B hB t' h => dfSym_trB V S p π q t B hB t' h
  labB := fun t B hB y hy => dfSym_labB V S p π q t B hB y hy
  useB := fun t B hB u hu => dfSym_useB V S p π q t B hB u hu

end DfSymGen

section DfCut

private theorem dfFoldr_min_one_le (l : List ℝ) : l.foldr min 1 ≤ 1 := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact (min_le_right _ _).trans ih

private theorem dfFoldr_min_le_of_mem {l : List ℝ} {a : ℝ} (ha : a ∈ l) : l.foldr min 1 ≤ a := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih ha)

private theorem dfLt_foldr_min {l : List ℝ} {x : ℝ} (h1 : x < 1) (h2 : ∀ a ∈ l, x < a) :
    x < l.foldr min 1 := by
  induction l with
  | nil => exact h1
  | cons c l ih =>
    exact lt_min (h2 c (by simp)) (ih fun a ha => h2 a (by simp [ha]))

private theorem dfRequestRadius_lt (V : PacketAtlas Tag F n b) (Q : PacketRequest m n k b)
    {x : ℝ} (h1 : x < 1) (h2 : ∀ y ∈ Q.labels, x < labelRadius V y) :
    x < requestRadius V Q := by
  unfold requestRadius
  apply dfLt_foldr_min h1
  intro a ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
  exact h2 y (Finset.mem_toList.mp hy)

private theorem dfRequestRadius_le_label (V : PacketAtlas Tag F n b) (Q : PacketRequest m n k b)
    {y : Bool × PacketLabel m} (hy : y ∈ Q.labels) : requestRadius V Q ≤ labelRadius V y := by
  unfold requestRadius
  exact dfFoldr_min_le_of_mem (List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hy, rfl⟩)

private theorem dfRequestRadius_le_one (V : PacketAtlas Tag F n b) (Q : PacketRequest m n k b) :
    requestRadius V Q ≤ 1 := by
  unfold requestRadius
  exact dfFoldr_min_one_le _

private theorem dfDist_two_mul (V : PacketAtlas Tag F n b) {Q Q' : PacketRequest m n k b}
    {z : ComplexSpace n} (hd : dist z (germPoint b) < 2 * requestRadius V Q)
    (hnew : ∀ y ∈ Q'.labels, y ∉ Q.labels → dist z (germPoint b) < labelRadius V y) :
    dist z (germPoint b) < 2 * requestRadius V Q' := by
  have hd0 : 0 ≤ dist z (germPoint b) := dist_nonneg
  have key : dist z (germPoint b) / 2 < requestRadius V Q' := by
    apply dfRequestRadius_lt
    · have := dfRequestRadius_le_one V Q
      linarith
    · intro y hy
      by_cases hyQ : y ∈ Q.labels
      · have := dfRequestRadius_le_label V Q hyQ
        linarith
      · have := hnew y hy hyQ
        linarith
  linarith

private theorem dfDist_new (V : PacketAtlas Tag F n b) {Q Q' : PacketRequest m n k b}
    {z : ComplexSpace n} (hd : dist z (germPoint b) < requestRadius V Q)
    (hnew : ∀ y ∈ Q'.labels, y ∉ Q.labels → dist z (germPoint b) < labelRadius V y) :
    dist z (germPoint b) < requestRadius V Q' := by
  apply dfRequestRadius_lt
  · have := dfRequestRadius_le_one V Q
    linarith
  · intro y hy
    by_cases hyQ : y ∈ Q.labels
    · have := dfRequestRadius_le_label V Q hyQ
      linarith
    · exact hnew y hy hyQ

/-- The room of a request cut at the atlases `Vs`: membership in the larger box. -/
private theorem dfRoomAll_larger (Vs : List (PacketAtlas Tag F n b)) (Q : PacketRequest m n k b)
    (z : ComplexSpace n) :
    z ∈ (leafRoomRequestAll Vs Q).ordinary.larger ↔
      z ∈ Q.ordinary.larger ∧ ∀ V ∈ Vs, dist z (germPoint b) < 2 * requestRadius V Q := by
  induction Vs generalizing Q with
  | nil => simp [leafRoomRequestAll]
  | cons V Vs ih =>
    have hlab : requestRadius V (leafRoomRequestAll Vs Q) = requestRadius V Q := by
      unfold requestRadius
      rw [leafRoomRequestAll_labels]
    show z ∈ (leafRoomRequestAll Vs Q).ordinary.larger ∩
        Metric.ball (germPoint b) (2 * requestRadius V (leafRoomRequestAll Vs Q)) ↔ _
    rw [Set.mem_inter_iff, ih, hlab, Metric.mem_ball, List.forall_mem_cons]
    tauto

private theorem dfRoomAll_smaller (Vs : List (PacketAtlas Tag F n b)) (Q : PacketRequest m n k b)
    (z : ComplexSpace n) :
    z ∈ (leafRoomRequestAll Vs Q).ordinary.smaller ↔
      z ∈ Q.ordinary.smaller ∧ ∀ V ∈ Vs, dist z (germPoint b) < requestRadius V Q := by
  induction Vs generalizing Q with
  | nil => simp [leafRoomRequestAll]
  | cons V Vs ih =>
    have hlab : requestRadius V (leafRoomRequestAll Vs Q) = requestRadius V Q := by
      unfold requestRadius
      rw [leafRoomRequestAll_labels]
    show z ∈ (leafRoomRequestAll Vs Q).ordinary.smaller ∩
        Metric.ball (germPoint b) (requestRadius V (leafRoomRequestAll Vs Q)) ↔ _
    rw [Set.mem_inter_iff, ih, hlab, Metric.mem_ball, List.forall_mem_cons]
    tauto

private theorem dfSel_larger (Vs : List (PacketAtlas Tag F n b)) (labels : Finset (Bool × PacketLabel m))
    (Q : PacketRequest m n k b) (z : ComplexSpace n) :
    z ∈ (leafRoomRequestSelected Vs labels Q).ordinary.larger ↔
      z ∈ Q.ordinary.larger ∧ ∀ V ∈ Vs,
        dist z (germPoint b) < 2 * requestRadius V ({ Q with labels := labels }) :=
  dfRoomAll_larger Vs { Q with labels := labels } z

private theorem dfSel_smaller (Vs : List (PacketAtlas Tag F n b)) (labels : Finset (Bool × PacketLabel m))
    (Q : PacketRequest m n k b) (z : ComplexSpace n) :
    z ∈ (leafRoomRequestSelected Vs labels Q).ordinary.smaller ↔
      z ∈ Q.ordinary.smaller ∧ ∀ V ∈ Vs,
        dist z (germPoint b) < requestRadius V ({ Q with labels := labels }) :=
  dfRoomAll_smaller Vs { Q with labels := labels } z

/-- The balls of the cut radii of the atlases `Vs` at one label. -/
private def dfBalls (Vs : List (PacketAtlas Tag F n b)) (y : Bool × PacketLabel m) :
    List (Set (ComplexSpace n)) :=
  Vs.map fun V => Metric.ball (germPoint b) (labelRadius V y)

private theorem dfBalls_nhds (Vs : List (PacketAtlas Tag F n b)) (y : Bool × PacketLabel m)
    {U : Set (ComplexSpace n)} (hU : U ∈ dfBalls Vs y) : U ∈ nhds (fun j => (b j : ℂ)) := by
  unfold dfBalls at hU
  obtain ⟨V, -, rfl⟩ := List.mem_map.mp hU
  exact Metric.ball_mem_nhds _ (labelRadius_pos V y)

private theorem dfBalls_mem (Vs : List (PacketAtlas Tag F n b)) (y : Bool × PacketLabel m)
    {V : PacketAtlas Tag F n b} (hV : V ∈ Vs) :
    Metric.ball (germPoint b) (labelRadius V y) ∈ dfBalls Vs y :=
  List.mem_map.mpr ⟨V, hV, rfl⟩

/-- The cut lists: the balls of the cut radii at the labels that an item generates. -/
private def dfCutLists (C : PacketCore Tag F n b) (Vs : List (PacketAtlas Tag F n b))
    (cutLabL : Bool × PacketLabel m → List (Bool × PacketLabel m))
    (cutLabT : TransitionRequest m → List (Bool × PacketLabel m))
    (cutBudget : ∀ (t : TransitionRequest m) (B : ℝ), t.budget ≤ B →
      ∀ y ∈ cutLabT t, y ∈ cutLabT { t with budget := B }) : ItemDomainLists m n b where
  transition := fun t => (cutLabT t).flatMap (fun y => dfBalls Vs y)
  label := fun x => (cutLabL x).flatMap (fun y => dfBalls Vs y)
  use := fun _ => []
  transition_nhds := fun _ U hU => by
    obtain ⟨y, -, hU'⟩ := List.mem_flatMap.mp hU
    exact dfBalls_nhds Vs y hU'
  label_nhds := fun _ U hU => by
    obtain ⟨y, -, hU'⟩ := List.mem_flatMap.mp hU
    exact dfBalls_nhds Vs y hU'
  use_nhds := fun _ U hU => by simp at hU
  transition_open := fun _ U hU => by
    obtain ⟨y, -, hU'⟩ := List.mem_flatMap.mp hU
    unfold dfBalls at hU'
    obtain ⟨V, -, rfl⟩ := List.mem_map.mp hU'
    exact Metric.isOpen_ball
  label_open := fun _ U hU => by
    obtain ⟨y, -, hU'⟩ := List.mem_flatMap.mp hU
    unfold dfBalls at hU'
    obtain ⟨V, -, rfl⟩ := List.mem_map.mp hU'
    exact Metric.isOpen_ball
  use_open := fun _ U hU => by simp at hU
  transition_budget := fun t B U hB hU => by
    obtain ⟨y, hy, hU'⟩ := List.mem_flatMap.mp hU
    exact List.mem_flatMap.mpr ⟨y, cutBudget t B hB y hy, hU'⟩

end DfCut

section DfCutFit

private theorem dfCut_fit (C : PacketCore Tag F n b) (Vs : List (PacketAtlas Tag F n b))
    (labsL labsR : Finset (Bool × PacketLabel m))
    (cutLabL : Bool × PacketLabel m → List (Bool × PacketLabel m))
    (cutLabT : TransitionRequest m → List (Bool × PacketLabel m))
    (cutBudget : ∀ (t : TransitionRequest m) (B : ℝ), t.budget ≤ B →
      ∀ y ∈ cutLabT t, y ∈ cutLabT { t with budget := B })
    {L R P P' : PacketRequest m n k b} {X₀ : ItemDomainLists m n b}
    (hX₀ : DemandItemFits C X₀ L R P P')
    (hgen : ∀ y ∈ labsR, y ∉ labsL →
      (∃ x ∈ R.labels, x ∉ L.labels ∧ y ∈ cutLabL x) ∨
        (∃ t ∈ R.transitions, t ∉ L.transitions ∧ y ∈ cutLabT t))
    (hmono : ∀ y ∈ labsL, y ∈ labsR) :
    DemandItemFits C (dfJoin X₀ (dfCutLists C Vs cutLabL cutLabT cutBudget)) L R
      (leafRoomRequestSelected Vs labsL P) (leafRoomRequestSelected Vs labsR P') := by
  obtain ⟨a, b', c, d⟩ := hX₀
  unfold DemandItemFits
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign α hα hNL
    exact dfNewBase_mono (dfLe_join_left _ _) (a sign α hα hNL)
  · intro U hU hUL hUR
    exact dfNewBase_mono (dfLe_join_left _ _) (b' U hU hUL hUR)
  · intro U hU
    exact dfNewBase_mono (dfLe_join_left _ _) (c U hU)
  · intro V W hVR hWR hWV hclos
    have hclos0 : ∀ U, PacketRequest.NewBaseItemDomain C X₀ L R U → closure V ⊆ U :=
      fun U hU => hclos U (dfNewBase_mono (dfLe_join_left _ _) hU)
    obtain ⟨D₁, D₂⟩ := d V W hVR hWR hWV hclos0
    have hnew : ∀ V' ∈ Vs, ∀ y ∈ labsR, y ∉ labsL → ∀ z ∈ V,
        dist z (germPoint b) < labelRadius V' y := by
      intro V' hV' y hy hyn z hz
      rcases hgen y hy hyn with ⟨x, hx, hxL, hyx⟩ | ⟨t, ht, htL, hyt⟩
      · have hmem : Metric.ball (germPoint b) (labelRadius V' y) ∈
            (dfJoin X₀ (dfCutLists C Vs cutLabL cutLabT cutBudget)).baseLabel C x :=
          dfBaseLabel_of_label C (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨y, hyx, dfBalls_mem Vs y hV'⟩))
        have hc := hclos _ (Or.inr (Or.inl ⟨x, hx, hxL, hmem⟩))
        exact Metric.mem_ball.mp (hc (subset_closure hz))
      · have hmem : Metric.ball (germPoint b) (labelRadius V' y) ∈
            (dfJoin X₀ (dfCutLists C Vs cutLabL cutLabT cutBudget)).baseTransition C t :=
          dfBaseTransition_of_transition C (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨y, hyt, dfBalls_mem Vs y hV'⟩))
        have hc := hclos _ (Or.inl ⟨t, ht, htL, hmem⟩)
        exact Metric.mem_ball.mp (hc (subset_closure hz))
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨hzP, hzV⟩ := hz
      obtain ⟨hzPL, hzR⟩ := (dfSel_larger Vs labsL P z).mp hzP
      refine (dfSel_larger Vs labsR P' z).mpr ⟨D₁ ⟨hzPL, hzV⟩, fun V' hV' => ?_⟩
      exact dfDist_two_mul V' (hzR V' hV') (fun y hy hy' => hnew V' hV' y hy hy' z hzV)
    · obtain ⟨hzP, hzW⟩ := hz
      obtain ⟨hzPS, hzR⟩ := (dfSel_smaller Vs labsL P z).mp hzP
      refine (dfSel_smaller Vs labsR P' z).mpr ⟨D₂ ⟨hzPS, hzW⟩, fun V' hV' => ?_⟩
      exact dfDist_new V' (hzR V' hV') (fun y hy hy' => hnew V' hV' y hy hy' z (hWV hzW))

end DfCutFit

section DfCutGen

variable (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (p : Fin m)
  (π : Space p.val)

/-- The labels that a label item generates in the cut of the derivative demand. -/
private def dfCutLabL (slot : ComplexDerivativeSlot (n + k)) (x : Bool × PacketLabel m) :
    List (Bool × PacketLabel m) :=
  (dfTailGen V S p π slot).labL x ++
    (bandsFrom p).toList.flatMap fun q => (dfSymGen V S p π q).labL x

private def dfTailCutLabT (slot : ComplexDerivativeSlot (n + k)) (t : TransitionRequest m) :
    List (Bool × PacketLabel m) :=
  (dfTailGen V S p π slot).labT t ++ ((dfTailGen V S p π slot).useT t).map fun u => (u.sign, u.label)

private def dfSymCutLabT (q : Fin m) (t : TransitionRequest m) : List (Bool × PacketLabel m) :=
  (dfSymGen V S p π q).labT t ++ ((dfSymGen V S p π q).useT t).map fun u => (u.sign, u.label)

/-- The coefficient keys generated by one transition of the derivative demand. -/
private def dfCutLabT (slot : ComplexDerivativeSlot (n + k)) (t : TransitionRequest m) :
    List (Bool × PacketLabel m) :=
  dfTailCutLabT V S p π slot t ++ (bandsFrom p).toList.flatMap fun q => dfSymCutLabT V S p π q t

private theorem dfCutLabT_budget (slot : ComplexDerivativeSlot (n + k)) (t : TransitionRequest m)
    (B : ℝ) (hB : t.budget ≤ B) (y : Bool × PacketLabel m) (hy : y ∈ dfCutLabT V S p π slot t) :
    y ∈ dfCutLabT V S p π slot { t with budget := B } := by
  unfold dfCutLabT at hy ⊢
  rcases List.mem_append.mp hy with h | h
  · apply List.mem_append_left
    rcases List.mem_append.mp h with listed | used
    · exact List.mem_append_left _ ((dfTailGen V S p π slot).labB t B hB y listed)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp used
      exact List.mem_append_right _ (List.mem_map.mpr
        ⟨u, (dfTailGen V S p π slot).useB t B hB u hu, rfl⟩)
  · obtain ⟨q, hq, hyq⟩ := List.mem_flatMap.mp h
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, ?_⟩)
    rcases List.mem_append.mp hyq with listed | used
    · exact List.mem_append_left _ ((dfSymGen V S p π q).labB t B hB y listed)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp used
      exact List.mem_append_right _ (List.mem_map.mpr
        ⟨u, (dfSymGen V S p π q).useB t B hB u hu, rfl⟩)

private theorem dfCut_gen (slot : ComplexDerivativeSlot (n + k)) (R : PacketRequest m n k b)
    (y : Bool × PacketLabel m)
    (hy : y ∈ derivTailCoefficientKeys V S p π slot R ∪
      (bandsFrom p).biUnion fun q => derivSymbolCoefficientKeys V S p π q R) :
    (∃ x ∈ R.labels, y ∈ dfCutLabL V S p π slot x) ∨
      (∃ t ∈ R.transitions, y ∈ dfCutLabT V S p π slot t) := by
  rcases Finset.mem_union.mp hy with h | h
  · rcases Finset.mem_union.mp h with listed | used
    · rcases (dfTailGen V S p π slot).labGen R y listed with ⟨x, hx, hyx⟩ | ⟨t, ht, hyt⟩
      · exact Or.inl ⟨x, hx, List.mem_append_left _ hyx⟩
      · exact Or.inr ⟨t, ht, List.mem_append_left _ (List.mem_append_left _ hyt)⟩
    · obtain ⟨u, hu, rfl⟩ := mem_derivativeUseKeys.mp used
      simp only [derivChildUses, List.mem_append, List.mem_flatMap] at hu
      rcases hu with ⟨t, ht, hu⟩ | ⟨t, ht, hu⟩
      · exact Or.inr ⟨t, ht, List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨u, List.mem_append_left _ (List.mem_flatMap.mpr hu), rfl⟩))⟩
      · exact Or.inr ⟨t, ht, List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨u, List.mem_append_right _ hu, rfl⟩))⟩
  · obtain ⟨q, hq, hyq⟩ := Finset.mem_biUnion.mp h
    rcases Finset.mem_union.mp hyq with listed | used
    · rcases (dfSymGen V S p π q).labGen R y listed with ⟨x, hx, hyx⟩ | ⟨t, ht, hyt⟩
      · exact Or.inl ⟨x, hx, List.mem_append_right _
          (List.mem_flatMap.mpr ⟨q, Finset.mem_toList.mpr hq, hyx⟩)⟩
      · exact Or.inr ⟨t, ht, List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨q, Finset.mem_toList.mpr hq, List.mem_append_left _ hyt⟩)⟩
    · obtain ⟨u, hu, rfl⟩ := mem_derivativeUseKeys.mp used
      obtain ⟨t, ht, htu⟩ := List.mem_flatMap.mp hu
      exact Or.inr ⟨t, ht, List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨q, Finset.mem_toList.mpr hq, List.mem_append_right _ (List.mem_map.mpr ⟨u, htu, rfl⟩)⟩)⟩

private theorem dfCut_labSub (slot : ComplexDerivativeSlot (n + k)) (R : PacketRequest m n k b)
    (x : Bool × PacketLabel m) (hx : x ∈ R.labels) (y : Bool × PacketLabel m)
    (hy : y ∈ dfCutLabL V S p π slot x) :
    y ∈ derivTailCoefficientKeys V S p π slot R ∪
      (bandsFrom p).biUnion fun q => derivSymbolCoefficientKeys V S p π q R := by
  unfold dfCutLabL at hy
  rcases List.mem_append.mp hy with h | h
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((dfTailGen V S p π slot).labSubL R x hx y h))
  · obtain ⟨q, hq, hyq⟩ := List.mem_flatMap.mp h
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨q, Finset.mem_toList.mp hq, Finset.mem_union_left _ ((dfSymGen V S p π q).labSubL R x hx y hyq)⟩)

private theorem dfCut_labSubT (slot : ComplexDerivativeSlot (n + k)) (R : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (y : Bool × PacketLabel m)
    (hy : y ∈ dfCutLabT V S p π slot t) :
    y ∈ derivTailCoefficientKeys V S p π slot R ∪
      (bandsFrom p).biUnion fun q => derivSymbolCoefficientKeys V S p π q R := by
  unfold dfCutLabT at hy
  rcases List.mem_append.mp hy with h | h
  · apply Finset.mem_union_left
    rcases List.mem_append.mp h with listed | used
    · exact Finset.mem_union_left _ ((dfTailGen V S p π slot).labSubT R t ht y listed)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp used
      rcases List.mem_append.mp hu with child | output
      · exact Finset.mem_union_right _ (mem_derivativeUseKeys.mpr
          ⟨u, List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, child⟩), rfl⟩)
      · exact Finset.mem_union_right _ (mem_derivativeUseKeys.mpr
          ⟨u, List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, output⟩), rfl⟩)
  · obtain ⟨q, hq, hyq⟩ := List.mem_flatMap.mp h
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_toList.mp hq, ?_⟩)
    rcases List.mem_append.mp hyq with listed | used
    · exact Finset.mem_union_left _ ((dfSymGen V S p π q).labSubT R t ht y listed)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp used
      exact Finset.mem_union_right _ (mem_derivativeUseKeys.mpr
        ⟨u, List.mem_flatMap.mpr ⟨t, ht, hu⟩, rfl⟩)

end DfCutGen

end DfAux


/- Proof sketch. The cut is now selected: `derivLeafDemand T slot σ R hR =
leafRoomRequestSelected (derivLeafAtlases T slot σ) (derivCutLabels T slot σ R) (derivDemand T slot σ R hR)`, cut only at
the labels of the derivative tail request and of the symbol requests, which are read from the request's items and the
fixed atlases (not from the abstract demands). Part 4 for the outer cut: an old cut label is controlled by the old
cut; every new cut label is generated by a new item of `R` (mixed fibers of a label, transition labels and children of
a transition), so list under that item the balls `Metric.ball (germPoint b) (labelRadius V y)` for `V ∈ derivLeafAtlases`
(a non-terminal label gives the unit ball); the nested demands' rooms by their own clauses 4, as in the selected cuts of
`sumLeafDemand_itemFits`/`productLeafDemand_itemFits` (Pending/SumItemFits.lean, ProductItemFits.lean). Earlier text:
`derivLeafDemand` was `leafRoomRequestAll (derivLeafAtlases T slot σ) (derivDemand T slot σ R hR)` (DerivAtlasDef.lean:53–92): the `unionReq` of the requested part, the tail's demand at `derivTailRequest` and the symbols' demands at `derivSymbolRequest … q` (DerivDefs.lean:197–260), each a flatMap over the request's labels, uses and transitions (mixed fibers, `derivTailTransitions`, `derivSourceChildren` below the budget). Take `X_T` from `T.demand_itemFits` and `X_q` from `(σ q _).demand_itemFits` (Blueprint, Differentiation.lean). Choose `X` item by item: for a transition, label pair or use `x`, the base lists (`ItemDomainLists.baseTransition`, `baseLabel`, `baseUse` of `C` and the nested tails' lists) of every base item the demand generates from `x` alone, and the balls of its room cuts (below). Each builder of the demand is a union, append, filter or flatMap over the request's labels, uses and transitions and fixed data (the atlases, the trees' children below a transition's budget, fixed root labels and background uses), so the generated items of one item are a finite list (`children_left_finite`), independent of the request, growing with a transition's budget (the windows `a < max 0 t.budget + 1` grow), and every listed set is a coefficient domain (`domain_open`, `contains_germ`), a base core's listed set (its nhds field), or a ball. Parts 1–3: a base item of the later demand that the earlier one lacks is generated by an item of `R` that `L` lacks (an item of `L` generates the same base items in both demands, the fixed items are in both): use `PacketRequest.newLabel_domain_mem` (Blueprint/Pending/NewLabelDomains.lean) for part 1. Part 2: the builders add no ordinary domain requirement beyond the request's (`{ R with … }` keeps the list; `unionReq` appends the parts' lists). Room (part 4): the cut `leafRoomRequestAll Vs` is a fold of `OrdinaryRoom.cut O (requestRadius V ·)` (LeafRoom.lean:54–100, LeafRoomDemand.lean:26), `requestRadius` the min over the labels of `labelRadius V` and `1`; list the ball `Metric.ball (germPoint b) (labelRadius V y)` for every label `y` and every atlas `V` of the cut generated by the item (a germ neighbourhood: `labelRadius_pos`). Under the hypothesis of part 4 (a room `(W, V)` inside `R`'s) every new label's ball contains `closure V`, hence `V` and `W ⊆ V`; an old label's radius is at least the earlier cut's; so a point of the earlier demand's larger box (inside the ball of radius `2 * requestRadius`) that lies in `V ⊆ R.ordinary.larger` lies in `R`'s larger box and in every ball of the later cut, and a point of its smaller box (radius `requestRadius`) in `W ⊆ R.ordinary.smaller` likewise. Each nested tail demand gives its own part 4 (its lists are included).
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/
/-- The cut demand of a derivative tail fits item by item on lists chosen once.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/
theorem derivLeafDemand_itemFits (T : PacketTailCore C D p π g) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) :
    ∃ X : ItemDomainLists m n b, ∀ (L R : PacketRequest m n k b) (hL : PrefixTailRequest p π L)
      (hR : PrefixTailRequest p π R), L.Refines R →
        DemandItemFits C X L R (derivLeafDemand T slot σ L hL) (derivLeafDemand T slot σ R hR) := by
  obtain ⟨Xt, hXt⟩ := dfTransfer C (dfTailGen T.atlas (symAtlas T.atlas σ) p π slot)
    (Q := PrefixTailRequest p π) (Qn := PrefixTailRequest p π)
    (fun R hR => (derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).tail R hR)
    (fun R hR => T.demand R hR) T.demand_itemFits
  have hsym : ∀ q : {q : Fin m // q ∈ bandsFrom p}, ∃ X : ItemDomainLists m n b,
      ∀ L R : PacketRequest m n k b, L.Refines R →
        DemandItemFits C X L R (symbolDemandAt T slot σ L q) (symbolDemandAt T slot σ R q) := by
    intro q
    obtain ⟨X, hX⟩ := dfTransfer C (dfSymGen T.atlas (symAtlas T.atlas σ) p π q.1)
      (Q := fun _ => True) (Qn := TailRequest q.1)
      (fun R _ => (derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).symbol q.1
        (mem_bandsFrom q.2) R)
      (fun R hR => (σ q.1 (mem_bandsFrom q.2)).demand R hR)
      (σ q.1 (mem_bandsFrom q.2)).demand_itemFits
    exact ⟨X, fun L R h => hX L R trivial trivial h⟩
  obtain ⟨Xf, hXf⟩ := dfFoldr_fit (C := C) (fun q R => symbolDemandAt T slot σ R q)
    (fun R => tailRequested p π R)
    ⟨ItemDomainLists.empty, fun L R _ => dfTailRequested_fit C p π⟩ hsym
    (bandsFrom p).attach.toList
  have hX₀ : ∀ (L R : PacketRequest m n k b) (hL : PrefixTailRequest p π L)
      (hR : PrefixTailRequest p π R), L.Refines R →
      DemandItemFits C (dfJoin (dfJoin ItemDomainLists.empty Xt) Xf) L R
        (derivDemand T slot σ L hL) (derivDemand T slot σ R hR) := fun L R hL hR h =>
    dfUnion_fit (dfUnion_fit (dfTailRequested_fit C p π) (hXt L R hL hR h)) (hXf L R h)
  refine ⟨dfJoin (dfJoin (dfJoin ItemDomainLists.empty Xt) Xf)
    (dfCutLists C (derivLeafAtlases T slot σ) (dfCutLabL T.atlas (symAtlas T.atlas σ) p π slot)
      (dfCutLabT T.atlas (symAtlas T.atlas σ) p π slot)
      (dfCutLabT_budget T.atlas (symAtlas T.atlas σ) p π slot)), fun L R hL hR h => ?_⟩
  obtain ⟨hLab, -, -, -, -, -, hTr, -⟩ := id h
  have hgen : ∀ y ∈ derivCutLabels T slot σ R, y ∉ derivCutLabels T slot σ L →
      (∃ x ∈ R.labels, x ∉ L.labels ∧
        y ∈ dfCutLabL T.atlas (symAtlas T.atlas σ) p π slot x) ∨
      (∃ t ∈ R.transitions, t ∉ L.transitions ∧
        y ∈ dfCutLabT T.atlas (symAtlas T.atlas σ) p π slot t) := by
    intro y hy hyL
    have hy' : y ∈ derivTailCoefficientKeys T.atlas (symAtlas T.atlas σ) p π slot R ∪
        (bandsFrom p).biUnion fun q => derivSymbolCoefficientKeys T.atlas (symAtlas T.atlas σ) p π q R :=
      hy
    rcases dfCut_gen T.atlas (symAtlas T.atlas σ) p π slot R y hy' with
      ⟨x, hx, hyx⟩ | ⟨t, ht, hyt⟩
    · refine Or.inl ⟨x, hx, fun hxL => hyL ?_, hyx⟩
      exact dfCut_labSub T.atlas (symAtlas T.atlas σ) p π slot L x hxL y hyx
    · refine Or.inr ⟨t, ht, fun htL => hyL ?_, hyt⟩
      exact dfCut_labSubT T.atlas (symAtlas T.atlas σ) p π slot L t htL y hyt
  have hmono : ∀ y ∈ derivCutLabels T slot σ L, y ∈ derivCutLabels T slot σ R := by
    intro y hy
    have hy' : y ∈ derivTailCoefficientKeys T.atlas (symAtlas T.atlas σ) p π slot L ∪
        (bandsFrom p).biUnion fun q => derivSymbolCoefficientKeys T.atlas (symAtlas T.atlas σ) p π q L :=
      hy
    rcases dfCut_gen T.atlas (symAtlas T.atlas σ) p π slot L y hy' with
      ⟨x, hx, hyx⟩ | ⟨t, ht, hyt⟩
    · exact dfCut_labSub T.atlas (symAtlas T.atlas σ) p π slot R x (hLab hx) y hyx
    · exact dfCut_labSubT T.atlas (symAtlas T.atlas σ) p π slot R t (hTr t ht) y hyt
  exact dfCut_fit C (derivLeafAtlases T slot σ) (derivCutLabels T slot σ L)
    (derivCutLabels T slot σ R) (dfCutLabL T.atlas (symAtlas T.atlas σ) p π slot)
    (dfCutLabT T.atlas (symAtlas T.atlas σ) p π slot)
    (dfCutLabT_budget T.atlas (symAtlas T.atlas σ) p π slot) (hX₀ L R hL hR h) hgen hmono

end Hilbert16.OwningSymbols
