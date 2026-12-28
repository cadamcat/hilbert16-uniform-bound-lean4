import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedBackgroundStability.ScalarLimits
/-! # Current scales on a fixed bounded background box -/

noncomputable section

namespace Hilbert16.PackageProofs.BoundedBackgroundStability

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- The time coordinate escapes uniformly over a fixed closed box.
Source: 02-flags.tex:197–217. -/
def boundedBackgroundFilter (m : ℕ) (M : ℝ) : Filter (ℕ × Space m) :=
  atTop ×ˢ Filter.principal {b | ∀ i, |b i| ≤ M}

theorem background_time_tendsto (m : ℕ) (M : ℝ) :
    Tendsto (Prod.fst : ℕ × Space m → ℕ) (boundedBackgroundFilter m M) atTop :=
  tendsto_fst

theorem background_box_eventually (m : ℕ) (M : ℝ) :
    ∀ᶠ t : ℕ × Space m in boundedBackgroundFilter m M, ∀ i, |t.2 i| ≤ M := by
  have h : ∀ᶠ b : Space m in Filter.principal {b | ∀ i, |b i| ≤ M},
      ∀ i, |b i| ≤ M := by simp
  exact h.prod_inr (atTop : Filter ℕ)

/-- Fixed free coordinates retain their original divergence on the whole box.
Source: 02-flags.tex:230–231. -/
theorem free_divergent {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F)
    (Z : ℕ → Space m → Space m)
    (hfree : ∀ q b l, Z q b (F.freeNode l) = A.scale q (F.freeNode l))
    (i : Fin m) (hi : i ∈ Set.range F.freeNode) (M : ℝ) :
    Tendsto (fun t : ℕ × Space m => Z t.1 t.2 i)
      (boundedBackgroundFilter m M) atTop := by
  obtain ⟨l, rfl⟩ := hi
  simp only [hfree]
  exact (A.diverges (F.freeNode l)).comp (background_time_tendsto m M)

/-- The ratios between fixed free coordinates retain their original limits.
Source: 02-flags.tex:230–231. -/
theorem free_separated {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F)
    (Z : ℕ → Space m → Space m)
    (hfree : ∀ q b l, Z q b (F.freeNode l) = A.scale q (F.freeNode l))
    (i j : Fin m) (hi : i ∈ Set.range F.freeNode) (hj : j ∈ Set.range F.freeNode)
    (hij : i < j) (M : ℝ) :
    Tendsto (fun t : ℕ × Space m => Z t.1 t.2 j / Z t.1 t.2 i)
      (boundedBackgroundFilter m M) (𝓝 0) := by
  obtain ⟨li, rfl⟩ := hi
  obtain ⟨lj, rfl⟩ := hj
  simp only [hfree]
  exact (A.hierarchy (F.freeNode li) (F.freeNode lj) hij).comp
    (background_time_tendsto m M)

end Hilbert16.PackageProofs.BoundedBackgroundStability
