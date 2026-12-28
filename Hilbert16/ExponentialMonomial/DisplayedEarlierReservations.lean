import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Earlier ambient items of a displayed subtree

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:141–158,315–354.
-/

set_option autoImplicit false

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (γ δ : Space m) (p : Fin m) {π : Space p.val}
  (scale otherScale : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  {L R : PacketRequest m n k b}

private theorem earlierOutputLabel_zero (hR : PrefixTailRequest p π R)
    {x : Bool × PacketLabel m} (used : x ∈ displayedOutputLabels F C γ scale R)
    (early : x.2.1.val < p.val) :
    ∃ v ∈ zeroPrefixUses m, x = (v.sign, v.label) := by
  rcases Finset.mem_union.mp used with input | transition
  · rcases Finset.mem_union.mp input with listed | zero
    · exact (not_lt_of_ge (hR.1 _ _ listed) early).elim
    · obtain ⟨v, hz, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp zero)
      exact ⟨v, hz, eq.symm⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp transition)
    exact (not_lt_of_ge ((hR.2 t ht).1) early).elim

private theorem earlierZero_factors_empty (zero : ∀ j : Fin m, j.val < p.val → γ j = 0)
    {v : PacketDomainUse m} (used : v ∈ zeroPrefixUses m) (early : v.label.1.val < p.val) :
    displayedNativeFactorLabels C γ (v.sign, v.label) = ∅ := by
  classical
  obtain ⟨sign, _, generated⟩ := List.mem_flatMap.mp used
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp generated
  have agrees : labelAgrees γ (⟨j.castSucc, 0⟩ : PacketLabel m) := by
    intro i
    exact (zero _ (i.isLt.trans early)).symm
  unfold displayedNativeFactorLabels
  dsimp only
  rw [dite_eq_left (show j.castSucc.val < m from j.isLt)]
  change (termFactors (displayedTerms C γ sign j 0)).image _ = ∅
  by_cases root : j.val = 0
  · simp [displayedTerms, root, termFactors, TaylorTerm.monomial]
  · simp [displayedTerms, root, agrees, termFactors, TaylorTerm.monomial]

/-- At every positive owning band the displayed source has an announced
zero coefficient at its earlier root. -/
theorem displayedSourceLabels_hasEarlierRoot (positive : 0 < p.val) :
    ∃ x ∈ displayedSourceLabels F C γ scale R, x.2.1.val < p.val := by
  classical
  let j : Fin m := ⟨0, positive.trans p.isLt⟩
  let u : PacketDomainUse m := ⟨false, ⟨j.castSucc, 0⟩, none, j, .band⟩
  have listed : u ∈ zeroPrefixUses m := List.mem_flatMap.mpr
    ⟨false, by simp, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
  exact ⟨(u.sign, u.label), Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem listed)))), positive⟩

/-- Before the subtree's band, every listed source label is one of the
signed zeros in the fixed ambient inventory. -/
theorem displayedSourceLabels_earlierFixed (hR : PrefixTailRequest p π R)
    (zero : ∀ j : Fin m, j.val < p.val → γ j = 0)
    {x : Bool × PacketLabel m} (used : x ∈ displayedSourceLabels F C γ scale R)
    (early : x.2.1.val < p.val) : ∃ v ∈ zeroPrefixUses m, x = (v.sign, v.label) := by
  classical
  rcases Finset.mem_union.mp used with input | factor
  · exact earlierOutputLabel_zero C γ p scale hR input early
  · obtain ⟨y, output, derived⟩ := Finset.mem_biUnion.mp factor
    have depth := (displayedNativeFactorLabels_sameBand C γ derived).2
    obtain ⟨v, fixed, rfl⟩ := earlierOutputLabel_zero C γ p scale hR output (depth ▸ early)
    rw [earlierZero_factors_empty C γ p zero fixed (depth ▸ early)] at derived
    exact (Finset.notMem_empty _ derived).elim

private theorem transitionUse_owner {t : TransitionRequest m} {u : PacketDomainUse m}
    (used : u ∈ transitionUses F C γ scale t) : u.owner = t.band := by
  rcases List.mem_cons.mp used with rfl | child
  · rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp child
    rfl

private theorem backgroundTransitionUse_owner {t : TransitionRequest m} {u : PacketDomainUse m}
    (used : u ∈ backgroundTransitionUses C γ t) : u.owner = t.band := by
  rcases List.mem_append.mp used with zero | factor
  · obtain ⟨_, _, children⟩ := List.mem_flatMap.mp zero
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp children
    rfl
  · obtain ⟨_, _, children⟩ := List.mem_flatMap.mp factor
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp children
    rfl

private theorem earlierMainUse_zero (hR : PrefixTailRequest p π R)
    {u : PacketDomainUse m} (used : u ∈ displayedMainUses F C γ scale R)
    (early : u.owner < p) (absent : ∀ v ∈ R.domainUses, v.owner = u.owner → v.region ≠ u.region) :
    u ∈ zeroPrefixUses m := by
  rcases List.mem_append.mp used with base | listed
  · rcases List.mem_append.mp base with input | zeros
    · rcases List.mem_append.mp input with direct | background
      · rcases List.mem_append.mp direct with occurrence | transition
        · exact (absent u occurrence rfl rfl).elim
        · obtain ⟨t, ht, origin⟩ := List.mem_flatMap.mp transition
          exact (not_lt_of_ge (hR.2 t ht).1 (transitionUse_owner C γ scale origin ▸ early)).elim
      · obtain ⟨t, ht, origin⟩ := List.mem_flatMap.mp background
        have entry : p ≤ t.band := by
          rcases List.mem_append.mp ht with old | deeper
          · exact (hR.2 t old).1
          · obtain ⟨t₀, old, rfl⟩ := List.mem_map.mp deeper
            exact (hR.2 t₀ old).1
        exact (not_lt_of_ge entry (backgroundTransitionUse_owner C γ origin ▸ early)).elim
    · exact zeros
  · obtain ⟨_, label, _, owner, _⟩ := PacketRequest.mem_mainBandUses listed
    exact (not_lt_of_ge (hR.1 _ _ label) (owner ▸ early)).elim

private theorem taylorFactorUse_depth {x : Bool × PacketLabel m} {u : PacketDomainUse m}
    (used : u ∈ taylorFactorUses C γ x) : u.owner.val = x.2.1.val := by
  unfold taylorFactorUses at used
  split_ifs at used
  · rcases List.mem_append.mp used with factor | zero
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp factor
      rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp zero
      rfl
  · exact (List.not_mem_nil used).elim

private theorem earlierZeroTaylorUses_fixed (zero : ∀ j : Fin m, j.val < p.val → γ j = 0)
    {v u : PacketDomainUse m} (fixed : v ∈ zeroPrefixUses m) (early : v.label.1.val < p.val)
    (used : u ∈ taylorFactorUses C γ (v.sign, v.label)) :
    ∃ (l j : Fin m) (sign : Bool),
      (⟨sign, ⟨j.castSucc, 0⟩, some l, j, .band⟩ : PacketDomainUse m) = u := by
  classical
  obtain ⟨sign, _, generated⟩ := List.mem_flatMap.mp fixed
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp generated
  unfold taylorFactorUses at used
  dsimp only at used
  rw [dite_eq_left (show j.castSucc.val < m from j.isLt)] at used
  have prefixZero : prefixOf γ j.val j.isLt.le = (0 : Space j.val) := by
    funext l
    exact zero _ (l.isLt.trans early)
  have terms := labelTerms_onPath C γ sign j.val j.isLt.le
  rw [prefixZero] at terms
  rcases List.mem_append.mp used with factor | fixedUse
  · obtain ⟨f, member, _⟩ := List.mem_map.mp factor
    have selected : f ∈ termFactors (labelTerms C γ sign j.val j.isLt.le (0 : Space j.val)) :=
      Finset.mem_toList.mp member
    rw [terms] at selected
    simp [termFactors, mainTerm] at selected
  · obtain ⟨l, _, rfl⟩ := List.mem_map.mp fixedUse
    exact ⟨l, j, sign, rfl⟩

private theorem earlierZeroTaylorUsesAt_fixed (zero : ∀ j : Fin m, j.val < p.val → γ j = 0)
    {v u : PacketDomainUse m} (fixed : v ∈ zeroPrefixUses m) (early : v.owner < p)
    (used : u ∈ taylorFactorUsesAt C γ v) : ∃ (l j : Fin m) (sign : Bool),
      (⟨sign, ⟨j.castSucc, 0⟩, some l, j, .band⟩ : PacketDomainUse m) = u := by
  classical
  have eq : v.owner.val = v.label.1.val ∧ v.region = .band := by
    obtain ⟨_, _, generated⟩ := List.mem_flatMap.mp fixed
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp generated
    exact ⟨rfl, rfl⟩
  unfold taylorFactorUsesAt at used
  split_ifs at used
  · obtain ⟨w, occurrence, rfl⟩ := List.mem_map.mp used
    have owner : w.owner = v.owner := Fin.ext ((taylorFactorUse_depth C γ occurrence).trans eq.1.symm)
    have region : w.region = v.region := (taylorFactorUses_own C γ _ occurrence).2.trans eq.2.symm
    have same : { w with owner := v.owner, region := v.region } = w := by
      rw [← owner, ← region]
    rw [same]
    exact earlierZeroTaylorUses_fixed C γ p zero fixed (eq.1 ▸ early) occurrence
  · exact (List.not_mem_nil used).elim

/-- The earlier owner reads one of the fixed signed zeros, one of their
background uses, or a terminal background zero. -/
theorem displayedSourceUses_earlierFixed (hR : PrefixTailRequest p π R)
    (zero : ∀ j : Fin m, j.val < p.val → γ j = 0)
    {u : PacketDomainUse m} (used : u ∈ displayedSourceUses F C γ scale R)
    (early : u.owner < p) (absent : ∀ v ∈ R.domainUses, v.owner = u.owner → v.region ≠ u.region) :
    u ∈ zeroPrefixUses m ∨
      (∃ (l j : Fin m) (sign : Bool), (⟨sign, ⟨j.castSucc, 0⟩, some l, j, .band⟩ : PacketDomainUse m) = u) ∨
      u ∈ terminalBackgroundUses C := by
  rcases List.mem_append.mp used with main | extra
  · exact Or.inl (earlierMainUse_zero C γ p scale hR main early absent)
  · rcases List.mem_append.mp extra with factors | terminal
    · apply Or.inr
      apply Or.inl
      rcases List.mem_append.mp factors with listed | occurrence
      · obtain ⟨x, selected, hfactor⟩ := List.mem_flatMap.mp listed
        have depth := taylorFactorUse_depth C γ hfactor
        obtain ⟨v, fixed, rfl⟩ := earlierOutputLabel_zero C γ p scale hR (Finset.mem_toList.mp selected)
          (depth ▸ early)
        exact earlierZeroTaylorUses_fixed C γ p zero fixed (depth ▸ early) hfactor
      · obtain ⟨v, selected, hfactor⟩ := List.mem_flatMap.mp occurrence
        obtain ⟨owner, region, _⟩ := taylorFactorUsesAt_sameOwner C γ v hfactor
        have fixed := earlierMainUse_zero C γ p scale hR selected (owner ▸ early)
          (fun w asked sameOwner sameRegion =>
            absent w asked (sameOwner.trans owner.symm) (sameRegion.trans region.symm))
        exact earlierZeroTaylorUsesAt_fixed C γ p zero fixed (owner ▸ early) hfactor
    · exact Or.inr (Or.inr terminal)

/-- Any previous displayed preparation of the same core lists the signed
zeros needed by an earlier owner. -/
theorem displayedSourceLabels_earlierAmbient (hR : PrefixTailRequest p π R)
    (zero : ∀ j : Fin m, j.val < p.val → γ j = 0)
    {x : Bool × PacketLabel m} (used : x ∈ displayedSourceLabels F C γ scale R)
    (early : x.2.1.val < p.val) : x ∈ displayedSourceLabels F C δ otherScale L := by
  obtain ⟨v, fixed, rfl⟩ := displayedSourceLabels_earlierFixed C γ p scale hR zero used early
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (List.mem_toFinset.mpr (List.mem_map_of_mem fixed))))

/-- The fixed earlier uses are paid by any previous displayed preparation
of the same core. -/
theorem displayedSourceUses_earlierAmbient (hR : PrefixTailRequest p π R)
    (zero : ∀ j : Fin m, j.val < p.val → γ j = 0)
    {u : PacketDomainUse m} (used : u ∈ displayedSourceUses F C γ scale R)
    (early : u.owner < p) (absent : ∀ v ∈ R.domainUses, v.owner = u.owner → v.region ≠ u.region) :
    u ∈ displayedSourceUses F C δ otherScale L := by
  classical
  rcases displayedSourceUses_earlierFixed C γ p scale hR zero used early absent with main | ⟨l, j, sign, rfl⟩ | last
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ main))
  · let v : PacketDomainUse m := ⟨sign, ⟨j.castSucc, 0⟩, none, j, .band⟩
    have vZero : v ∈ zeroPrefixUses m := List.mem_flatMap.mpr
      ⟨sign, by cases sign <;> simp, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
    have announced : (v.sign, v.label) ∈ (displayedOutputLabels F C δ otherScale L).toList :=
      Finset.mem_toList.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
        (List.mem_toFinset.mpr (List.mem_map_of_mem vZero))))
    have use : (⟨sign, ⟨j.castSucc, 0⟩, some l, j, .band⟩ : PacketDomainUse m) ∈
        taylorFactorUses C δ (v.sign, v.label) := by
      unfold taylorFactorUses v
      dsimp only
      rw [dite_eq_left (show j.castSucc.val < m from j.isLt)]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩)
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨_, announced, use⟩)))
  · exact List.mem_append_right _ (List.mem_append_right _ last)

/-- All source transitions remain at or beyond the owning band of the
selected subtree. The finite budget enlargements and factor requests keep
the band of the transition which selected them. -/
theorem displayedSourceRequest_transitionsAtOrAfter
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scale sign j l))
    (hR : PrefixTailRequest p π R) (u : TransitionRequest m)
    (listed : u ∈ (displayedSourceRequest F C γ scale scaleRep R).transitions) : p ≤ u.band := by
  rcases List.mem_append.mp listed with source | factor
  · rcases List.mem_append.mp source with original | deepened
    · exact (hR.2 u original).1
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp deepened
      exact (hR.2 t ht).1
  · obtain ⟨t, ht, used⟩ := List.mem_flatMap.mp factor
    rcases List.mem_cons.mp used with rfl | other
    · exact (hR.2 t ht).1
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp other
      exact (hR.2 t ht).1

end Hilbert16.ExponentialMonomial
