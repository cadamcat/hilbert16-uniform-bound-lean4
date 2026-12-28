import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SumDefs
/-!
# The summand request

Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The facts about the summand request that the sum tail records. -/
structure SummandSpec (p : Fin m) (π : Space p.val) (V₁ V₂ : PacketAtlas Tag F n b) : Prop where
  tail : ∀ R : PacketRequest m n k b, PrefixTailRequest p π R →
    PrefixTailRequest p π (summandRequest V₁ V₂ R)
  guarded : ∀ R : PacketRequest m n k b, TailUsesGuarded R →
    TailUsesGuarded (summandRequest V₁ V₂ R)
  loose : ∀ R : PacketRequest m n k b, RequestControlsLoose (summandRequest V₁ V₂ R) R
  raiseSideWeight : ∀ (R : PacketRequest m n k b) (W : ℝ),
    summandRequest V₁ V₂ (R.raiseSideWeight W) = (summandRequest V₁ V₂ R).raiseSideWeight W
  growthExtension : ∀ L R : PacketRequest m n k b, L.GrowthExtension R →
    (summandRequest V₁ V₂ L).GrowthExtension (summandRequest V₁ V₂ R)

/- Proof sketch. `tail`: labels of `R` keep their level; child labels have level
`t.band + 1 ≥ p` for a transition `t` of `R` (`p ≤ t.band`); transitions keep band and prefix.
`guarded`: child uses have owner `t.band`, label level `t.band + 1`, region `fringe`.
`loose`: a record update of `R` in uses and transitions only (compare `factorSpec`).
`raiseSideWeight`: `rfl`. `growthExtension`: labels, uses and transitions are monotone in
`R.labels`, `R.domainUses`, `R.transitions` (`Finset.union`, `List.flatMap`, `List.map`); other
fields copied from `L.GrowthExtension R`. -/

section

open Classical

private theorem summandChildUses_mono (V₁ V₂ : PacketAtlas Tag F n b)
    {L R : PacketRequest m n k b} (h : ∀ t ∈ L.transitions, t ∈ R.transitions) :
    ∀ u ∈ summandChildUses V₁ V₂ L, u ∈ summandChildUses V₁ V₂ R := by
  intro u hu
  obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp (by simpa only [summandChildUses] using hu)
  simpa only [summandChildUses] using List.mem_flatMap_of_mem (h t ht) hu

private theorem summandTransitions_mono (V₁ V₂ : PacketAtlas Tag F n b)
    {L R : PacketRequest m n k b} (h : ∀ t ∈ L.transitions, t ∈ R.transitions) :
    ∀ t ∈ (summandRequest V₁ V₂ L).transitions, t ∈ (summandRequest V₁ V₂ R).transitions := by
  intro t ht
  simp only [summandRequest, List.mem_map] at ht
  obtain ⟨t₀, ht₀, rfl⟩ := ht
  simpa only [summandRequest, List.mem_map] using List.mem_map_of_mem (h t₀ ht₀)

/-- The summand request. Source: 04-calculus.tex:245–313. -/
theorem summandSpec {p : Fin m} {π : Space p.val} (V₁ V₂ : PacketAtlas Tag F n b) :
    SummandSpec (n := n) (k := k) (b := b) p π V₁ V₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨hLab, hTr⟩ := hR
    refine ⟨?_, ?_⟩
    · exact hLab
    · intro t ht
      simp only [summandRequest, List.mem_map] at ht
      obtain ⟨t₀, ht₀, rfl⟩ := ht
      exact hTr t₀ ht₀
  · intro R hR u hu hnone
    simp only [summandRequest, List.mem_append] at hu
    rcases hu with hu | hu
    · exact hR u hu hnone
    · obtain ⟨t, _, hu⟩ := List.mem_flatMap.mp (by simpa only [summandChildUses] using hu)
      obtain ⟨_a, _, rfl⟩ := List.mem_map.mp hu
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · intro R
    exact ⟨rfl, subset_rfl, rfl, rfl, rfl, le_rfl, le_rfl, rfl, rfl, rfl, rfl⟩
  · intro _R _W
    rfl
  · intro L R h
    obtain ⟨hLabels, hJoins, _hDerivs, hUses, hSide, hEps, hTrans, hNorms, hJet, hTaylor, hBack,
        hSmall, hLarge⟩ := h.refines
    refine ⟨⟨hLabels, hJoins, h.derivatives, ?_, hSide, hEps, summandTransitions_mono V₁ V₂ hTrans,
        hNorms, hJet, hTaylor, hBack, hSmall, hLarge⟩, h.retainedJoins, h.derivatives,
      h.maximumJoinEpsilon, h.normalizations, h.jetOrder, h.taylorOrder, h.backstep,
      h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant⟩
    · intro u hu
      simp only [summandRequest, List.mem_append] at hu ⊢
      rcases hu with hu | hu
      · exact Or.inl (hUses u hu)
      · exact Or.inr (summandChildUses_mono V₁ V₂ hTrans u hu)

end

end Hilbert16.OwningSymbols
