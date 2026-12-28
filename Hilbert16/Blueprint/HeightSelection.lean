import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
/-! # Height comparisons preserved by further subsequences -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- The finite height comparisons have been selected: different ordered
blocks are separated by every fixed exponential iterate.
Source: 02-flags.tex:17–23,51–71,223–230. -/
def SelectedHeightComparisons {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F) : Prop :=
  HeightSeparated A

/-- Reindex an exact flag along a specified increasing subsequence. -/
def FlagSequence.reindex {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) : FlagSequence F where
  scale q := A.scale (σ q)
  positive q i := A.positive (σ q) i
  diverges i := (A.diverges i).comp hσ.tendsto_atTop
  hierarchy i j hij := (A.hierarchy i j hij).comp hσ.tendsto_atTop
  background q := A.background (σ q)
  backgroundLimit := A.backgroundLimit
  background_converges := A.background_converges.comp hσ.tendsto_atTop
  exact_dependency q i hi := A.exact_dependency (σ q) i hi

theorem SameHeight.reindex {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F}
    {i j : Fin m} (h : SameHeight A i j) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    SameHeight (A.reindex σ hσ) i j := by
  exact ⟨⟨h.1.choose, hσ.tendsto_atTop.eventually h.1.choose_spec⟩,
    ⟨h.2.choose, hσ.tendsto_atTop.eventually h.2.choose_spec⟩⟩

/-- Selected different blocks cannot merge under a further subsequence. -/
theorem SelectedHeightComparisons.sameHeight_iff {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} (hA : SelectedHeightComparisons A) (σ : ℕ → ℕ)
    (hσ : StrictMono σ) (i j : Fin m) :
    SameHeight (A.reindex σ hσ) i j ↔ SameHeight A i j := by
  constructor
  · intro h
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases hA i j hij with hs | hd
      · exact hs
      · obtain ⟨N, hN⟩ := h.1
        obtain ⟨q, hq, hq'⟩ := (hN.and (hσ.tendsto_atTop.eventually (hd N))).exists
        exact False.elim ((not_lt_of_ge hq) hq')
    · exact ⟨⟨0, Filter.Eventually.of_forall (fun _ => le_rfl)⟩,
        ⟨0, Filter.Eventually.of_forall (fun _ => le_rfl)⟩⟩
    · rcases hA j i hji with hs | hd
      · exact ⟨hs.2, hs.1⟩
      · obtain ⟨N, hN⟩ := h.2
        obtain ⟨q, hq, hq'⟩ := (hN.and (hσ.tendsto_atTop.eventually (hd N))).exists
        exact False.elim ((not_lt_of_ge hq) hq')
  · exact fun h => h.reindex σ hσ

theorem SelectedHeightComparisons.reindex {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} (hA : SelectedHeightComparisons A) (σ : ℕ → ℕ)
    (hσ : StrictMono σ) : SelectedHeightComparisons (A.reindex σ hσ) := by
  intro i j hij
  rcases hA i j hij with h | h
  · exact Or.inl (h.reindex σ hσ)
  · exact Or.inr (fun N => hσ.tendsto_atTop.eventually (h N))

/-- The dependent/free cut condition transports once height comparisons are
selected, rather than merely undecided on the initial sequence.
Source: 02-flags.tex:51–71,159–188. -/
theorem saturation_cut_reindex {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F}
    (hheights : SelectedHeightComparisons A)
    (hcut : ∀ i j, i ∉ Set.range F.freeNode → j ∈ Set.range F.freeNode → SameHeight A i j →
      i < j ∧ Tendsto (fun q => Real.log (A.scale q j) / Real.log (A.scale q i)) atTop (𝓝 0))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    ∀ i j, i ∉ Set.range F.freeNode → j ∈ Set.range F.freeNode →
      SameHeight (A.reindex σ hσ) i j →
      i < j ∧ Tendsto (fun q => Real.log ((A.reindex σ hσ).scale q j) /
        Real.log ((A.reindex σ hσ).scale q i)) atTop (𝓝 0) := by
  intro i j hi hj hb
  obtain ⟨hij, hlim⟩ := hcut i j hi hj ((hheights.sameHeight_iff σ hσ i j).mp hb)
  exact ⟨hij, hlim.comp hσ.tendsto_atTop⟩

/-- The selected height blocks and the dependent/free cut both survive
any further increasing subsequence. Source: 02-flags.tex:17–23,51–71. -/
theorem Saturated.reindex {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F}
    (hA : Saturated A) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    Saturated (A.reindex σ hσ) := by
  exact ⟨SelectedHeightComparisons.reindex hA.1 σ hσ,
    saturation_cut_reindex hA.1 hA.2 σ hσ⟩

#print axioms Saturated.reindex
#print axioms SelectedHeightComparisons.sameHeight_iff
#print axioms SelectedHeightComparisons.reindex
#print axioms saturation_cut_reindex

end Hilbert16.Blueprint
