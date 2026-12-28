import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.TransitionWindowDomainsFinite
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.IndependentDerivatives.Pending.BaseItemBudget
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.CanonicalRoom
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-! # The transition lists of the polynomial core grow with the budget -/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/- Proof sketch. Write `t' := { t with budget := B }`; sign, band and prefix are those of `t`.
(1) Budget monotonicity of the sub-expression transitions, by induction on the polynomial `p`
(SourceRequirements.lean, `polyTransitionSources`): for `M ≤ M'`, every `(q, α, N)` among the
sources at `M` has a source `(q, α, N')` at `M'` with `N ≤ N'`. Constants and inputs keep the
budget; sums pass both sides; products raise both factors to `max 0 M - min 0 c + 1`, monotone in
`M` (`max_le_max`), and the fibres do not read the budget.
(2) `List.mem_append` on the five parts of `polyTransitionLists A p t`.
  - Base transitions: `t` goes to `t'` and an input transition `⟨sign, band, α, N⟩` of
    `polyTransitionSourceTransitions` to `⟨sign, band, α, N'⟩` by (1); in each core `X` of
    `polyBaseCores A`, `ItemDomainLists.baseTransition_budget X ItemDomainLists.empty`
    (IndependentDerivatives/Pending/BaseItemBudget.lean) moves the set up.
  - Labels: the parent does not read the budget; a source label of `t` is a prefix of the parent of
    a sub-expression transition (same at `t'` by (1)) or a source prefix of a child below its cutoff:
    `sourcePrefixTruncation` keeps the children `< max 0 N + 1` (`exact_terms`), and these grow
    with `N`.
  - Fringe uses: the truncation children of the polynomial tree below `max 0 t.budget + 1` are below
    `max 0 B + 1`.
  - Leaves: as for the source labels, by (1) and `exact_terms`.
  - Kept balls: the parent does not read the budget; the leaf balls follow the leaves.
source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,280–313.
constants: none. -/
/-- A source truncation keeps each of its children when the budget grows. -/
private theorem polyPrefix_terms_budgetMono {T : PacketTree m n b} {sign : Bool} {j : Fin m}
    {α : Space j.val} {M M' : ℝ} (h : M ≤ M') {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation T sign j α M).terms) :
    a ∈ (sourcePrefixTruncation T sign j α M').terms := by
  have hc : (sourcePrefixTruncation T sign j α M).cutoff ≤
      (sourcePrefixTruncation T sign j α M').cutoff := by
    show max 0 M + 1 ≤ max 0 M' + 1
    have := max_le_max (le_refl (0 : ℝ)) h
    linarith
  obtain ⟨h1, h2⟩ := ((sourcePrefixTruncation T sign j α M).exact_terms a).mp ha
  exact ((sourcePrefixTruncation T sign j α M').exact_terms a).mpr ⟨h1, lt_of_lt_of_le h2 hc⟩

/-- Each sub-expression transition at a budget has, at every larger budget, a counterpart with the
same polynomial and prefix and a budget at least as large. -/
private theorem polySources_budget_mono (A : PacketTuple C s) (sign : Bool)
    (p : PacketPolynomial s) :
    ∀ (j : Fin m) (α : Space j.val) (M M' : ℝ), M ≤ M' →
      ∀ q ∈ polyTransitionSources A sign p j α M,
        ∃ N', (q.1, q.2.1, N') ∈ polyTransitionSources A sign p j α M' ∧ q.2.2 ≤ N' := by
  induction p with
  | constant z =>
    intro j α M M' hM q hq
    simp only [polyTransitionSources, List.mem_singleton] at hq
    subst hq
    exact ⟨M', by simp [polyTransitionSources], hM⟩
  | input i =>
    intro j α M M' hM q hq
    simp only [polyTransitionSources, List.mem_singleton] at hq
    subst hq
    exact ⟨M', by simp [polyTransitionSources], hM⟩
  | add f g ihf ihg =>
    intro j α M M' hM q hq
    simp only [polyTransitionSources, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hq | hq
    · exact ⟨M', by simp [polyTransitionSources], hM⟩
    · obtain ⟨N', hN', hle⟩ := ihf j α M M' hM q hq
      refine ⟨N', ?_, hle⟩
      simp only [polyTransitionSources, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl hN')
    · obtain ⟨N', hN', hle⟩ := ihg j α M M' hM q hq
      refine ⟨N', ?_, hle⟩
      simp only [polyTransitionSources, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr hN')
  | mul f g ihf ihg =>
    intro j α M M' hM q hq
    have hM1 : ∀ c : ℝ, max 0 M - min 0 c + 1 ≤ max 0 M' - min 0 c + 1 := fun c => by
      have := max_le_max (le_refl (0 : ℝ)) hM
      linarith
    simp only [polyTransitionSources, List.mem_cons, List.mem_flatMap, List.mem_append] at hq
    rcases hq with rfl | ⟨q', hq', hq | hq⟩
    · exact ⟨M', by simp [polyTransitionSources], hM⟩
    · obtain ⟨N', hN', hle⟩ := ihf j q'.1 _ _ (hM1 _) q hq
      refine ⟨N', ?_, hle⟩
      simp only [polyTransitionSources, List.mem_cons, List.mem_flatMap, List.mem_append]
      exact Or.inr ⟨q', hq', Or.inl hN'⟩
    · obtain ⟨N', hN', hle⟩ := ihg j q'.2 _ _ (hM1 _) q hq
      refine ⟨N', ?_, hle⟩
      simp only [polyTransitionSources, List.mem_cons, List.mem_flatMap, List.mem_append]
      exact Or.inr ⟨q', hq', Or.inr hN'⟩

/-- The window domains of a transition are contained in those at a larger budget. -/
private theorem polyWindow_budget_mono (K : PacketCore Tag F n b)
    (t : TransitionRequest m) (B : ℝ) (hB : t.budget ≤ B) (U : Set (ComplexSpace n))
    (hU : U ∈ PacketRequest.transitionWindowDomains K t) :
    U ∈ PacketRequest.transitionWindowDomains K { t with budget := B } := by
  have hfin := PacketRequest.transitionWindowDomains_finite K { t with budget := B }
  unfold PacketRequest.transitionWindowDomains at hU ⊢
  simp only [hfin, ↓reduceDIte]
  rw [Finset.mem_toList, Set.Finite.mem_toFinset]
  split_ifs at hU with h
  · rw [Finset.mem_toList, Set.Finite.mem_toFinset] at hU
    obtain ⟨sign, α, hα, a, ha, hcond, rfl⟩ := hU
    refine ⟨sign, α, hα, a, ?_, hcond, rfl⟩
    show a < max 0 B + 1
    exact lt_of_lt_of_le ha (by linarith [max_le_max (le_refl (0 : ℝ)) hB])
  · simp at hU

/-- The base list of a transition at a budget is contained in its base list at every larger
budget. -/
private theorem polyItemBase_budget (K : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (t : TransitionRequest m) (B : ℝ) (hB : t.budget ≤ B) (U : Set (ComplexSpace n))
    (hU : U ∈ ItemDomainLists.baseTransition K X t) :
    U ∈ ItemDomainLists.baseTransition K X { t with budget := B } := by
  simp only [ItemDomainLists.baseTransition, List.mem_append] at hU ⊢
  rcases hU with (hW | hD) | hX
  · exact Or.inl (Or.inl (polyWindow_budget_mono K t B hB U hW))
  · exact Or.inl (Or.inr (K.transitionDomains_budget t B U hB hD))
  · exact Or.inr (X.transition_budget t B U hB hX)

/-- The base domains of a transition on every base and input core grow with the budget. -/
private theorem polyBase_budget (A : PacketTuple C s) (t : TransitionRequest m) (B : ℝ)
    (hB : t.budget ≤ B) (U : Set (ComplexSpace n)) (hU : U ∈ polyBaseTransition A t) :
    U ∈ polyBaseTransition A { t with budget := B } := by
  unfold polyBaseTransition at hU ⊢
  obtain ⟨K, hK, hUK⟩ := List.mem_flatMap.mp hU
  exact List.mem_flatMap.mpr
    ⟨K, hK, polyItemBase_budget K ItemDomainLists.empty t B hB U hUK⟩

/-- An input transition of the sub-expression transitions has, at a larger budget, a counterpart
with the same sign, band and prefix and a budget at least as large. -/
private theorem polySourceTrans_budget (A : PacketTuple C s) (p : PacketPolynomial s)
    (t : TransitionRequest m) (B : ℝ) (hB : t.budget ≤ B) (x : TransitionRequest m)
    (hx : x ∈ polyTransitionSourceTransitions A p t) :
    ∃ N', x.budget ≤ N' ∧
      ({ x with budget := N' } : TransitionRequest m) ∈
        polyTransitionSourceTransitions A p { t with budget := B } := by
  unfold polyTransitionSourceTransitions at hx ⊢
  obtain ⟨⟨q1, α, N⟩, hq, hx⟩ := List.mem_flatMap.mp hx
  cases q1 with
  | constant z => simp at hx
  | add f g => simp at hx
  | mul f g => simp at hx
  | input e =>
    simp at hx
    subst hx
    obtain ⟨N', hN', hle⟩ :=
      polySources_budget_mono A t.sign p t.band t.prefixValues t.budget B hB _ hq
    exact ⟨N', hle, List.mem_flatMap.mpr ⟨_, hN', by simp⟩⟩

/-- Increasing the budget retains each generated input transition at a
budget at least as large. Source: 03-separation.tex:91–98,1146–1162;
04-calculus.tex:46–77,280–313. -/
theorem polyTransitionSourceTransitions_budget_mono (A : PacketTuple C s)
    (p : PacketPolynomial s) (t : TransitionRequest m) (B : ℝ)
    (hB : t.budget ≤ B) (x : TransitionRequest m)
    (hx : x ∈ polyTransitionSourceTransitions A p t) :
    ∃ N', x.budget ≤ N' ∧
      ({ x with budget := N' } : TransitionRequest m) ∈
        polyTransitionSourceTransitions A p { t with budget := B } := by
  exact polySourceTrans_budget A p t B hB x hx

open Classical in
/-- The source labels of a transition grow with its budget. -/
private theorem polySourceLabels_budget (A : PacketTuple C s) (p : PacketPolynomial s)
    (t : TransitionRequest m) (B : ℝ) (hB : t.budget ≤ B) (x : Bool × PacketLabel m)
    (hx : x ∈ polyTransitionSourceLabels A p t) :
    x ∈ polyTransitionSourceLabels A p { t with budget := B } := by
  unfold polyTransitionSourceLabels at hx ⊢
  obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨N', hN', hle⟩ :=
    polySources_budget_mono A t.sign p t.band t.prefixValues t.budget B hB q
      (List.mem_toFinset.mp hq)
  refine Finset.mem_biUnion.mpr ⟨(q.1, q.2.1, N'), List.mem_toFinset.mpr hN', ?_⟩
  rcases Finset.mem_union.mp hxq with h | h
  · exact Finset.mem_union_left _ h
  · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨a, polyPrefix_terms_budgetMono hle ha, hxa⟩)

/-- The fringe uses of a transition grow with its budget. -/
private theorem polyTransFringe_budget (A : PacketTuple C s) (p : PacketPolynomial s)
    (t : TransitionRequest m) (B : ℝ) (hB : t.budget ≤ B) (U : Set (ComplexSpace n))
    (hU : U ∈ (polyTransitionFringeUses A p t).flatMap (polyUseLists A p)) :
    U ∈ (polyTransitionFringeUses A p { t with budget := B }).flatMap (polyUseLists A p) := by
  obtain ⟨u, hu, hUu⟩ := List.mem_flatMap.mp hU
  refine List.mem_flatMap.mpr ⟨u, ?_, hUu⟩
  unfold polyTransitionFringeUses at hu ⊢
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
  exact List.mem_map.mpr
    ⟨a, Finset.mem_toList.mpr (polyPrefix_terms_budgetMono hB (Finset.mem_toList.mp ha)), rfl⟩

/-- Increasing the budget keeps the raw uses of every selected cut. -/
theorem polySourceTransitionUsesAt_budget_mono (A : PacketTuple C s) (p : PacketPolynomial s)
    (t : TransitionRequest m) (B : ℝ) (hB : t.budget ≤ B)
    {u : PacketDomainUse m} (used : u ∈ polySourceTransitionUsesAt A p t) :
    u ∈ polySourceTransitionUsesAt A p { t with budget := B } := by
  obtain ⟨⟨q, β, N⟩, hq, used⟩ := List.mem_flatMap.mp used
  obtain ⟨N', selected, wider⟩ :=
    polySources_budget_mono A t.sign p t.band t.prefixValues t.budget B hB (q, β, N) hq
  refine List.mem_flatMap.mpr ⟨(q, β, N'), selected, ?_⟩
  rcases List.mem_append.mp used with parent | child
  · exact List.mem_append_left _ parent
  · obtain ⟨a, ha, item⟩ := List.mem_flatMap.mp child
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨a, Finset.mem_toList.mpr (polyPrefix_terms_budgetMono wider (Finset.mem_toList.mp ha)), item⟩)

/-- A finite transition keeps the uses paid at its current depth as its
truncation budget grows. -/
theorem polyTransitionItemUses_budget_mono (A : PacketTuple C s) (p : PacketPolynomial s)
    (t : TransitionRequest m) (B : ℝ) (hB : t.budget ≤ B)
    {u : PacketDomainUse m} (used : u ∈ polyTransitionItemUses A p t) :
    u ∈ polyTransitionItemUses A p { t with budget := B } := by
  rcases List.mem_append.mp used with ordinary | source
  · apply List.mem_append_left
    rcases List.mem_append.mp ordinary with fringe | parent
    · obtain ⟨v, hv, item⟩ := List.mem_flatMap.mp fringe
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,
        List.mem_map.mpr ⟨a, Finset.mem_toList.mpr
          (polyPrefix_terms_budgetMono hB (Finset.mem_toList.mp ha)), rfl⟩, item⟩)
    · exact List.mem_append_right _ parent
  · exact List.mem_append_right _ (polySourceTransitionUsesAt_budget_mono A p t B hB source)

/-- The leaves of a transition grow with its budget. -/
private theorem polyLeaves_budget (A : PacketTuple C s) (p : PacketPolynomial s)
    (t : TransitionRequest m) (B : ℝ) (hB : t.budget ≤ B)
    (x : PacketPolynomial s × Bool × Space m) (hx : x ∈ polyTransitionLeaves A p t) :
    x ∈ polyTransitionLeaves A p { t with budget := B } := by
  unfold polyTransitionLeaves at hx ⊢
  dsimp only
  split_ifs at hx ⊢ with hlast
  · obtain ⟨v, hv, hxv⟩ := List.mem_flatMap.mp hx
    obtain ⟨a, ha, hxa⟩ := List.mem_map.mp hxv
    obtain ⟨N', hN', hle⟩ :=
      polySources_budget_mono A t.sign p t.band t.prefixValues t.budget B hB v hv
    exact List.mem_flatMap.mpr ⟨(v.1, v.2.1, N'), hN',
      List.mem_map.mpr ⟨a, Finset.mem_toList.mpr
        (polyPrefix_terms_budgetMono hle (Finset.mem_toList.mp ha)), hxa⟩⟩
  · simp at hx

/-- The base-and-label part of the transition list grows with its budget. -/
private theorem polyTransLabel_budget (A : PacketTuple C s) (p : PacketPolynomial s)
    (t : TransitionRequest m) (B : ℝ) (hB : t.budget ≤ B) (U : Set (ComplexSpace n))
    (hU : U ∈ (polyLabelSources A p (polyTransitionParent t) ++
      (polyTransitionSourceLabels A p t).toList).flatMap (polyBaseLabel A)) :
    U ∈ (polyLabelSources A p (polyTransitionParent { t with budget := B }) ++
      (polyTransitionSourceLabels A p { t with budget := B }).toList).flatMap
        (polyBaseLabel A) := by
  obtain ⟨x, hx, hUx⟩ := List.mem_flatMap.mp hU
  refine List.mem_flatMap.mpr ⟨x, ?_, hUx⟩
  rcases List.mem_append.mp hx with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _
      (Finset.mem_toList.mpr (polySourceLabels_budget A p t B hB x (Finset.mem_toList.mp h)))

/-- The base-transition part of the transition list grows with its budget. -/
private theorem polyTransBase_budget (A : PacketTuple C s) (p : PacketPolynomial s)
    (t : TransitionRequest m) (B : ℝ) (hB : t.budget ≤ B) (U : Set (ComplexSpace n))
    (hU : U ∈ (t :: polyTransitionSourceTransitions A p t).flatMap (polyBaseTransition A)) :
    U ∈ ({ t with budget := B } ::
      polyTransitionSourceTransitions A p { t with budget := B }).flatMap
        (polyBaseTransition A) := by
  obtain ⟨x, hx, hUx⟩ := List.mem_flatMap.mp hU
  rcases List.mem_cons.mp hx with hxt | hx
  · rw [hxt] at hUx
    exact List.mem_flatMap.mpr ⟨{ t with budget := B }, by simp, polyBase_budget A t B hB U hUx⟩
  · obtain ⟨N', hN, hmem⟩ := polySourceTrans_budget A p t B hB x hx
    exact List.mem_flatMap.mpr
      ⟨{ x with budget := N' }, List.mem_cons_of_mem _ hmem,
        polyBase_budget A x N' hN U hUx⟩

/-- The leaf-domain part of the transition list grows with its budget. -/
private theorem polyLeafDomains_budget (A : PacketTuple C s) (p : PacketPolynomial s)
    (t : TransitionRequest m) (B : ℝ) (hB : t.budget ≤ B) (U : Set (ComplexSpace n))
    (hU : U ∈ (polyTransitionLeaves A p t).map
      fun x => (polyTerminalCoefficient A x.1 x.2.1 x.2.2).domain) :
    U ∈ (polyTransitionLeaves A p { t with budget := B }).map
      fun x => (polyTerminalCoefficient A x.1 x.2.1 x.2.2).domain := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hU
  exact List.mem_map.mpr ⟨x, polyLeaves_budget A p t B hB x hx, rfl⟩

/-- A larger budget at the same sign, band and prefix lists every domain that the polynomial core
lists for the smaller one.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,280–313. -/
theorem polyTransitionLists_budget (A : PacketTuple C s) (p : PacketPolynomial s) :
    ∀ (t : TransitionRequest m) (B : ℝ) (U : Set (ComplexSpace n)), t.budget ≤ B →
      U ∈ polyTransitionLists A p t → U ∈ polyTransitionLists A p { t with budget := B } := by
  intro t B U hB hU
  unfold polyTransitionLists at hU ⊢
  rcases List.mem_append.mp hU with hU | huses
  swap
  · obtain ⟨u, hu, used⟩ := List.mem_flatMap.mp huses
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨u, polyTransitionItemUses_budget_mono A p t B hB hu, used⟩)
  apply List.mem_append_left
  simp only [List.mem_append] at hU ⊢
  rcases hU with (((h1 | h2) | h3) | h4) | h5
  · exact Or.inl (Or.inl (Or.inl (Or.inl (polyTransBase_budget A p t B hB U h1))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (polyTransLabel_budget A p t B hB U h2))))
  · exact Or.inl (Or.inl (Or.inr (polyTransFringe_budget A p t B hB U h3)))
  · exact Or.inl (Or.inr (polyLeafDomains_budget A p t B hB U h4))
  · refine Or.inr ?_
    rcases List.mem_cons.mp h5 with rfl | h5
    · exact List.mem_cons_self
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h5
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, polyLeaves_budget A p t B hB x hx, rfl⟩)

end Hilbert16.PacketCalculus
