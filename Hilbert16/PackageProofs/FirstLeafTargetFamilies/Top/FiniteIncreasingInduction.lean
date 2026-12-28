import Mathlib.Data.Finset.Max
/-!
# Increasing induction on a finite set

Each element is treated after all smaller elements of the same finite set.
Source: 03-separation.tex:1288–1299.
-/

namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

/-- A finite ordered set admits induction from all strictly smaller elements. -/
theorem leaf_finite_increasing_induction {α : Type} [LinearOrder α] {s : Finset α}
    {P : α → Prop} (step : ∀ a ∈ s, (∀ t ∈ s, t < a → P t) → P a) :
    ∀ a ∈ s, P a := by
  classical
  by_contra h
  simp only [not_forall] at h
  obtain ⟨a, ha, hbad⟩ := h
  let bad := s.filter fun t => ¬ P t
  have nonempty : bad.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hbad⟩⟩
  have least := Finset.min'_mem bad nonempty
  have good : P (bad.min' nonempty) := by
    apply step _ (Finset.mem_filter.mp least).1
    intro t ht hlt
    by_contra hnot
    have hmem : t ∈ bad := Finset.mem_filter.mpr ⟨ht, hnot⟩
    exact (not_le_of_gt hlt) (Finset.min'_le bad t hmem)
  exact (Finset.mem_filter.mp least).2 good

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
