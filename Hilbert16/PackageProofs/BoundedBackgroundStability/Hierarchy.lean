import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedBackgroundStability.Basic
import Hilbert16.PackageProofs.BoundedBackgroundStability.DependentComparison
import Hilbert16.PackageProofs.BoundedBackgroundStability.DependentDivergence
import Hilbert16.PackageProofs.BoundedBackgroundStability.FreeBoundary
import Hilbert16.PackageProofs.BoundedBackgroundStability.FreeComparison
noncomputable section

namespace Hilbert16.PackageProofs.BoundedBackgroundStability

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Descending induction gives the hierarchy on the whole fixed background
box, with the actual current scales in every ratio.
Source: 02-flags.tex:223–247. -/
theorem uniform_hierarchy {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (Z : ℕ → Space m → Space m)
    (hpos : ∀ q b i, 0 < Z q b i)
    (hfree : ∀ q b l, Z q b (F.freeNode l) = A.scale q (F.freeNode l))
    (hdep : ∀ q b i, i ∉ Set.range F.freeNode →
      Real.log (Z q b i) = ∑ j, F.coefficient i j * Z q b j + b i)
    (hA : Saturated A) (M : ℝ) (hM : 0 ≤ M) (i : Fin m) :
    Tendsto (fun t : ℕ × Space m => Z t.1 t.2 i)
        (boundedBackgroundFilter m M) atTop ∧
      ∀ j, i < j → Tendsto (fun t : ℕ × Space m => Z t.1 t.2 j / Z t.1 t.2 i)
        (boundedBackgroundFilter m M) (𝓝 0) := by
  have aux : ∀ r : ℕ, ∀ i : Fin m, m - i.val = r →
      Tendsto (fun t : ℕ × Space m => Z t.1 t.2 i)
          (boundedBackgroundFilter m M) atTop ∧
        ∀ j, i < j → Tendsto (fun t : ℕ × Space m => Z t.1 t.2 j / Z t.1 t.2 i)
          (boundedBackgroundFilter m M) (𝓝 0) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro i hir
      by_cases hi : i ∈ Set.range F.freeNode
      · exact ⟨free_divergent A Z hfree i hi M,
          fun j hij => free_before A Z hpos hfree hdep hA i hi j hij M hM⟩
      · have hlater : ∀ j : Fin m, i < j → m - j.val < r := by
          intro j hij
          have hj := j.isLt
          omega
        have hdiv : ∀ j, i < j → Tendsto (fun t : ℕ × Space m => Z t.1 t.2 j)
            (boundedBackgroundFilter m M) atTop :=
          fun j hij => (ih _ (hlater j hij) j rfl).1
        have hsep : ∀ j l, i < j → j < l →
            Tendsto (fun t : ℕ × Space m => Z t.1 t.2 l / Z t.1 t.2 j)
              (boundedBackgroundFilter m M) (𝓝 0) :=
          fun j l hij hjl => (ih _ (hlater j hij) j rfl).2 l hjl
        refine ⟨dependent_divergent Z hpos hdep M i hi hdiv hsep, ?_⟩
        intro j hij
        by_cases hj : j ∈ Set.range F.freeNode
        · exact dependent_free_separated A Z hpos hfree hdep hA M i hi j hj hij hdiv hsep
        · exact dependent_separated A Z hpos hfree hdep M i j hi hj hij hdiv hsep
  exact aux (m - i.val) i rfl

#print axioms uniform_hierarchy

end Hilbert16.PackageProofs.BoundedBackgroundStability
