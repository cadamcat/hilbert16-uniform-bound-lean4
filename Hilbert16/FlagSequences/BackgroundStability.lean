import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.BackgroundHeightSeparation
import Hilbert16.FlagSequences.BackgroundTail
import Hilbert16.FlagSequences.DependentBackgroundGaps
import Hilbert16.FlagSequences.FreeBackgroundCut
import Hilbert16.FlagSequences.UniformBackgrounds
/-!
# Stability of saturated flags under bounded backgrounds

Descending through the actual nodes proves uniform divergence and every
later-to-earlier ratio. Free nodes use selected height separation; dependent
nodes use positive leading relations and exact affine logarithmic gaps.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Bounded background variations preserve the entire actual scale hierarchy
uniformly on each fixed background box. Source: 02-flags.tex:223–247. -/
theorem background_uniform_hierarchy {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (V : RealBackgroundVariation A) (hA : Saturated A)
    (M : ℝ) (hM : 0 ≤ M) (i : Fin m) :
    Tendsto (fun t : ℕ × Space m => V.scale t.1 t.2 i)
        (backgroundVariationFilter m M) atTop ∧
      ∀ j, i < j → Tendsto (fun t : ℕ × Space m => V.scale t.1 t.2 j / V.scale t.1 t.2 i)
        (backgroundVariationFilter m M) (𝓝 0) := by
  have aux : ∀ r : ℕ, ∀ i : Fin m, m - i.val = r →
      Tendsto (fun t : ℕ × Space m => V.scale t.1 t.2 i)
          (backgroundVariationFilter m M) atTop ∧
        ∀ j, i < j → Tendsto (fun t : ℕ × Space m => V.scale t.1 t.2 j / V.scale t.1 t.2 i)
          (backgroundVariationFilter m M) (𝓝 0) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro i hir
      by_cases hi : i ∈ Set.range F.freeNode
      · exact ⟨variation_free_divergent V i hi M,
          fun j hij => variation_free_before A V hA i hi j hij M hM⟩
      · have hlater : ∀ j : Fin m, i < j → m - j.val < r := by
          intro j hij
          have hj := j.isLt
          omega
        let T : BackgroundTail V M i := {
          divergent := fun j hij => (ih _ (hlater j hij) j rfl).1
          separated := fun j l hij hjl => (ih _ (hlater j hij) j rfl).2 l hjl }
        refine ⟨tail_dependent_divergent V M i hi T, ?_⟩
        intro j hij
        by_cases hj : j ∈ Set.range F.freeNode
        · exact tail_free_separated A V hA M i hi T j hj hij
        · exact tail_dependent_separated A V M i j hi hj hij T
  exact aux (m - i.val) i rfl

/-- Uniform hierarchy gives affine leading comparisons using the actual
reevaluated denominator and arbitrary uniformly bounded remainders.
Source: 02-flags.tex:197–259. -/
theorem bounded_background_stability {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (hA : Saturated A) (V : RealBackgroundVariation A) :
    Nonempty (StableBackgroundScales V) := by
  exact ⟨stableBackgroundsOfHierarchy V
    (fun M hM i => (background_uniform_hierarchy A V hA M hM i).1)
    (fun M hM i j hij => (background_uniform_hierarchy A V hA M hM i).2 j hij)⟩

#print axioms background_uniform_hierarchy
#print axioms bounded_background_stability

end Hilbert16.FlagSequences

namespace Hilbert16.Blueprint.Packages

/-- Exact bounded-background stability on a saturated height-selected flag.
Source: 02-flags.tex:17–23,197–259. -/
theorem flag_bounded_background_stability_proof {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (hA : Saturated A) (V : RealBackgroundVariation A) :
    Nonempty (StableBackgroundScales V) :=
  Hilbert16.FlagSequences.bounded_background_stability A hA V

#print axioms flag_bounded_background_stability_proof

end Hilbert16.Blueprint.Packages
