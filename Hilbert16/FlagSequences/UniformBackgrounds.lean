import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.Separation.Flags
/-!
# Uniform filters for bounded background variation

The time coordinate escapes uniformly over the whole bounded background box.
Free scale values remain fixed, and an ordered current-scale family supplies
all affine leading-term comparisons on this same uniform filter.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- The time coordinate tends to infinity over the full background box. -/
theorem background_time_tendsto (m : ℕ) (M : ℝ) :
    Tendsto (Prod.fst : ℕ × Space m → ℕ) (backgroundVariationFilter m M) atTop :=
  tendsto_fst

/-- The actual varying backgrounds lie in the prescribed common box. -/
theorem background_box_eventually (m : ℕ) (M : ℝ) :
    ∀ᶠ t : ℕ × Space m in backgroundVariationFilter m M, ∀ i, |t.2 i| ≤ M := by
  have h : ∀ᶠ b : Space m in Filter.principal {b | ∀ i, |b i| ≤ M}, ∀ i, |b i| ≤ M := by simp
  exact h.prod_inr (atTop : Filter ℕ)

/-- A free node has exactly its original selected value for every background. -/
theorem variation_free_value {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F}
    (V : RealBackgroundVariation A) (i : Fin m) (hi : i ∈ Set.range F.freeNode)
    (q : ℕ) (b : Space m) : V.scale q b i = A.scale q i := by
  obtain ⟨l, rfl⟩ := hi
  exact V.free_fixed q b l

/-- Original free divergence holds uniformly on every background box. -/
theorem variation_free_divergent {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F}
    (V : RealBackgroundVariation A) (i : Fin m) (hi : i ∈ Set.range F.freeNode) (M : ℝ) :
    Tendsto (fun t : ℕ × Space m => V.scale t.1 t.2 i)
      (backgroundVariationFilter m M) atTop := by
  simp only [variation_free_value V i hi]
  exact (A.diverges i).comp (background_time_tendsto m M)

/-- The ordered ratios between free nodes remain unchanged uniformly. -/
theorem variation_free_separated {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F}
    (V : RealBackgroundVariation A) (i j : Fin m)
    (hi : i ∈ Set.range F.freeNode) (hj : j ∈ Set.range F.freeNode) (hij : i < j) (M : ℝ) :
    Tendsto (fun t : ℕ × Space m => V.scale t.1 t.2 j / V.scale t.1 t.2 i)
      (backgroundVariationFilter m M) (𝓝 0) := by
  simp only [variation_free_value V i hi, variation_free_value V j hj]
  exact (A.hierarchy i j hij).comp (background_time_tendsto m M)

/-- Uniform divergence and hierarchy imply the full affine assertion with
the actual current scale in the denominator. Source: 02-flags.tex:248–259. -/
theorem stableBackgroundsOfHierarchy {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F}
    (V : RealBackgroundVariation A)
    (hdiv : ∀ M : ℝ, 0 ≤ M → ∀ i,
      Tendsto (fun t : ℕ × Space m => V.scale t.1 t.2 i)
        (backgroundVariationFilter m M) atTop)
    (hsep : ∀ M : ℝ, 0 ≤ M → ∀ i j, i < j →
      Tendsto (fun t : ℕ × Space m => V.scale t.1 t.2 j / V.scale t.1 t.2 i)
        (backgroundVariationFilter m M) (𝓝 0)) : StableBackgroundScales V where
  divergent := hdiv
  separated := hsep
  affine := by
    intro M hM c j remainder hc hbefore hbound
    let S : Hilbert16.Separation.OrderedScaleFamily (backgroundVariationFilter m M) m := {
      value := fun i t => V.scale t.1 t.2 i
      positive := fun i t => V.positive t.1 t.2 i
      divergent := hdiv M hM
      separated := hsep M hM }
    exact S.tendsto_affine_div_leading hc hbefore hbound

/-- An all-free flag is stable under every bounded background variation.
Source: 02-flags.tex:230–231. -/
theorem all_free_background_stability {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (V : RealBackgroundVariation A)
    (hfree : ∀ i, i ∈ Set.range F.freeNode) : Nonempty (StableBackgroundScales V) := by
  exact ⟨stableBackgroundsOfHierarchy V
    (fun M _ i => variation_free_divergent V i (hfree i) M)
    (fun M _ i j hij => variation_free_separated V i j (hfree i) (hfree j) hij M)⟩

#print axioms background_time_tendsto
#print axioms background_box_eventually
#print axioms variation_free_value
#print axioms variation_free_divergent
#print axioms variation_free_separated
#print axioms stableBackgroundsOfHierarchy
#print axioms all_free_background_stability

end Hilbert16.FlagSequences
