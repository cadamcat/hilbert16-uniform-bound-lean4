import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.MasterChildRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepExpansionSupport
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.CombinedChildRoom
/-! # Original domains for finite nonterminal deep series -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The common auxiliary room contains the entire allowed deep factor set. -/
theorem deepChildFactorSet_subset_common {d : ℕ} (K : BandChildren m d)
    (parents : List (TaylorTerm m d)) (terms : List (TaylorTerm m (d + 1)))
    (hparent : ∀ f ∈ termFactors parents, ∀ a ∈ K.kids f.1 f.2,
      (f.1, Fin.snoc f.2 a) ∈ termFactors terms)
    (hzero : ∀ l a, a ∈ K.kids l 0 → (l, Fin.snoc (0 : Space d) a) ∈ termFactors terms) :
    deepChildFactorSet K parents ⊆ termFactors terms := by
  intro f hf
  rcases Finset.mem_union.mp hf with hf | hf
  · obtain ⟨l, _, hf⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hf
    exact hzero l a ha
  · obtain ⟨g, hg, hf⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hf
    exact hparent g hg a ha

/-- All complete finite deep series are smooth in any room containing
their original child factors. No quantitative growth assumption is needed. -/
theorem nonterminalDeepSeries_smooth
    {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m} (hnext : j.val + 1 < m)
    (K : BandChildren m j.val) (parents : List (TaylorTerm m j.val))
    (P : TaylorSeries m (j.val + 1)) (hP : TaylorSeries.FactorsWithin (deepChildFactorSet K parents) P)
    (s : CurrentRoom C sign j) {terms : List (TaylorTerm m (j.val + 1))}
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩ terms)
    (hD : deepChildFactorSet K parents ⊆ termFactors terms) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => TaylorSeries.value (S.valuation x) (s.scaleValue j x) P)
      (s.domain ∩ S.domain) :=
  TaylorRoom.series_value_smooth s S P (fun p hp f hf => hD (hP p hp f hf))

/-- The actual term error against its original deep finite expansion is
smooth on the common parent and child room. -/
theorem nonterminalTermDeepExpansion_error_smooth
    {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m} (hnext : j.val + 1 < m)
    (K : BandChildren m j.val) (parents : List (TaylorTerm m j.val))
    (S0 : TaylorRoom C sign j parents) {terms : List (TaylorTerm m (j.val + 1))}
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩ terms)
    (hD : deepChildFactorSet K parents ⊆ termFactors terms)
    (τ : TaylorTerm m j.val) (hτ : τ ∈ parents) (M : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => τ.value (S0.valuation x) -
      TaylorSeries.value (S.valuation x) (S0.room.scaleValue j x) (BandExpansion.expandTerm F K j.isLt M τ))
      (S0.domain ∩ S.domain) := by
  have hsub : S0.domain ∩ S.domain ⊆ S0.room.domain ∩ S.domain :=
    fun x hx => ⟨((S0.mem_domain x).mp hx.1).1, hx.2⟩
  exact ((TaylorRoom.term_value_smooth S0 τ (fun f hf => mem_termFactors hτ hf)).mono inter_subset_left).sub
    ((nonterminalDeepSeries_smooth hnext K parents _
      (BandExpansion.expandTerm_factorsWithin F K parents j.isLt M τ hτ) S0.room S hD).mono hsub)

end Hilbert16.ExponentialMonomial
