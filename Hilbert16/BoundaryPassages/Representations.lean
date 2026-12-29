import Hilbert16.Blueprint.Subdivision.Templates.GeometricWordRepresentation
import Hilbert16.BoundaryPassages.Counting
import Hilbert16.BoundaryPassages.PassageGeometry
/-! # Actual word representations with bounded length -/

noncomputable section

namespace Hilbert16.BoundaryPassages

open Set Hilbert16.Blueprint

/-- A simple period interval has at most one extra event from its repeated endpoint. -/
theorem finite_period_events {z : ℝ → Plane} {T : ℝ} {B : Set Plane} {N : ℕ}
    (hsimple : Set.InjOn z (Ico 0 T)) (hcount : (range z ∩ B).encard ≤ N) :
    ∃ E : Finset ℝ, E.card ≤ N + 1 ∧
      ∀ t ∈ Icc 0 T, z t ∈ B → t ∈ E := by
  classical
  let E₀ : Set ℝ := Ico 0 T ∩ z ⁻¹' B
  have hc : E₀.encard ≤ N := (encard_le_encard_of_injOn
    (f := z) (s := E₀) (t := range z ∩ B)
    (fun t ht => ⟨⟨t, rfl⟩, ht.2⟩) (hsimple.mono inter_subset_left)).trans hcount
  have hfinite := finite_of_encard_le_coe hc
  have hcard : hfinite.toFinset.card ≤ N := by
    rw [hfinite.encard_eq_coe_toFinset_card] at hc
    exact_mod_cast hc
  refine ⟨insert T hfinite.toFinset, (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hcard 1), ?_⟩
  intro t ht hB
  rcases ht.2.lt_or_eq with hlt | rfl
  · exact Finset.mem_insert_of_mem (hfinite.mem_toFinset.mpr ⟨⟨ht.1, hlt⟩, hB⟩)
  · exact Finset.mem_insert_self _ _

end Hilbert16.BoundaryPassages
