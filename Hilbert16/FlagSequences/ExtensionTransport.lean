import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.Extensions
/-!
# Transport through exact flag extensions

A refinement after consumption of an ordinary coordinate still composes all
old scale and dependent-row data. Retained ordinary coordinates give a fixed
continuous linear projection back to the earlier ordinary space.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Exact flag extensions compose without requiring retention of a consumed
ordinary coordinate. Source: 02-flags.tex:159–188. -/
def composeFlagExtension {m k n : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n}
    (E : FlagExtension A) (D : FlagExtension E.flag) : FlagExtension A where
  scaleCount := D.scaleCount
  freeCount := D.freeCount
  ordinaryCount := D.ordinaryCount
  signature := D.signature
  flag := D.flag
  subsequence := E.subsequence ∘ D.subsequence
  strictMono := E.strictMono.comp D.strictMono
  oldNode := E.oldNode.trans D.oldNode
  old_scale := by
    intro q i
    rw [RelEmbedding.coe_trans, Function.comp_apply, D.old_scale, E.old_scale]
    rfl
  old_dependent := fun i hi => D.old_dependent (E.oldNode i) (E.old_dependent i hi)
  old_background := by
    intro q i hi
    rw [RelEmbedding.coe_trans, Function.comp_apply,
      D.old_background q (E.oldNode i) (E.old_dependent i hi), E.old_background _ i hi]
    rfl
  old_coefficient := by
    intro i hi j
    rw [RelEmbedding.coe_trans, Function.comp_apply, Function.comp_apply,
      D.old_coefficient (E.oldNode i) (E.old_dependent i hi), E.old_coefficient i hi j]
  no_new_old_terms := by
    intro i hi j hj
    change D.signature.coefficient (D.oldNode (E.oldNode i)) j = 0
    by_cases hjD : j ∈ Set.range D.oldNode
    · obtain ⟨l, rfl⟩ := hjD
      rw [D.old_coefficient (E.oldNode i) (E.old_dependent i hi)]
      apply E.no_new_old_terms i hi
      rintro ⟨a, ha⟩
      exact hj ⟨a, congrArg D.oldNode ha⟩
    · exact D.no_new_old_terms (E.oldNode i) (E.old_dependent i hi) j hjD

/-- Project any finite coordinate tuple to its prescribed retained slots. -/
def ordinaryCoordinateProjection {n N : ℕ} (p : Fin n → Fin N) :
    Space N →L[ℝ] Space n :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (p i))

@[simp] theorem ordinaryCoordinateProjection_apply {n N : ℕ} (p : Fin n → Fin N)
    (t : Space N) (i : Fin n) : ordinaryCoordinateProjection p t i = t (p i) := rfl

/-- Projection along the retained slots gives the exact earlier selected
ordinary tuple, so every earlier affine residual can be pulled back. -/
theorem retained_ordinary_projection {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} (D : RetainingExtension A) (q : ℕ) :
    ordinaryCoordinateProjection D.retainedOrdinary (D.flag.ordinary q) =
      A.ordinary (D.subsequence q) := by
  ext i
  exact D.retained_values q i

#print axioms composeFlagExtension
#print axioms ordinaryCoordinateProjection
#print axioms retained_ordinary_projection

end Hilbert16.FlagSequences
