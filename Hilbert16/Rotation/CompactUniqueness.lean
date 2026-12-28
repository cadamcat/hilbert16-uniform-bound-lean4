import Hilbert16.Flows.Basic
/-!
# Uniqueness on a compact trajectory segment

A continuously differentiable autonomous vector field has a uniform Lipschitz constant on the
union of two compact trajectory images. The interval uniqueness theorem then identifies them.
-/

noncomputable section

namespace Hilbert16.Rotation

open Set

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compact trajectory segments with the same initial value coincide for a locally Lipschitz
vector field. -/
theorem eqOn_compact_solution_segments {F : E → E} {x y : ℝ → E} {a b : ℝ}
    (hF : LocallyLipschitz F)
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (F (x t)) t)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (F (y t)) t)
    (hstart : x a = y a) : EqOn x y (Icc a b) := by
  have hxc : ContinuousOn x (Icc a b) := fun t ht => (hx t ht).continuousAt.continuousWithinAt
  have hyc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  let K : Set E := x '' Icc a b ∪ y '' Icc a b
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hxc).union
    (isCompact_Icc.image_of_continuousOn hyc)
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    hF.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => F) (s := fun _ => K) (fun _ _ => hL)
    hxc (fun t ht => (hx t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)
    hyc (fun t ht => (hy t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) hstart

end Hilbert16.Rotation
