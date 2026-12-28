import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedBackgroundStability.Basic
import Hilbert16.PackageProofs.BoundedBackgroundStability.FreeComparison.Envelope
noncomputable section

namespace Hilbert16.PackageProofs.BoundedBackgroundStability

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Every later current scale stays negligible below an unchanged earlier
free scale of a saturated flag.
Source: 02-flags.tex:223–231. -/
-- Bound each current scale by a fixed exponential iterate of its old scale.
-- For two free nodes the ratio is unchanged. If the later node is dependent,
-- saturation puts it in a different height block from the earlier free node.
-- The selected height separation then dominates its finite exponential bound.
theorem free_before {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (Z : ℕ → Space m → Space m)
    (hpos : ∀ q b i, 0 < Z q b i)
    (hfree : ∀ q b l, Z q b (F.freeNode l) = A.scale q (F.freeNode l))
    (hdep : ∀ q b i, i ∉ Set.range F.freeNode →
      Real.log (Z q b i) = ∑ j, F.coefficient i j * Z q b j + b i)
    (hA : Saturated A) (i : Fin m) (hi : i ∈ Set.range F.freeNode)
    (j : Fin m) (hij : i < j) (M : ℝ) (hM : 0 ≤ M) :
    Tendsto (fun t : ℕ × Space m => Z t.1 t.2 j / Z t.1 t.2 i)
      (boundedBackgroundFilter m M) (𝓝 0) := by
  by_cases hj : j ∈ Set.range F.freeNode
  · exact free_separated A Z hfree i j hi hj hij M
  · have hdifferent : ¬ SameHeight A i j := by
      intro hsame
      have hji := (hA.2 j i hj hi ⟨hsame.2, hsame.1⟩).1
      exact lt_asymm hij hji
    have hsmall := (FreeComparison.different_height_iterate_ratio A hA.1 i j hij
      hdifferent (2 * (m - j.val))).comp (background_time_tendsto m M)
    obtain ⟨l, rfl⟩ := hi
    simp only [hfree]
    apply squeeze_zero' ?_ ?_ hsmall
    · exact Eventually.of_forall fun t =>
        div_nonneg (hpos t.1 t.2 j).le (A.positive t.1 (F.freeNode l)).le
    · filter_upwards [FreeComparison.exponential_envelope A Z hpos hfree hdep M hM j]
        with t ht
      exact div_le_div_of_nonneg_right ht (A.positive t.1 (F.freeNode l)).le

end Hilbert16.PackageProofs.BoundedBackgroundStability
