import Mathlib.Data.ENat.SuccOrder
import Hilbert16.Blueprint.Systems
/-! # Extended cardinality from bounds on arbitrary finite selections -/

namespace Hilbert16.Blueprint

universe u

/-- A bound for every finite selection asserts finiteness of the entire set;
no individual finiteness hypothesis is needed. -/
theorem encard_le_of_finset_bound {α : Type u} (S : Set α) (B : ℕ)
    (h : ∀ F : Finset α, (∀ x ∈ F, x ∈ S) → F.card ≤ B) : S.encard ≤ B := by
  classical
  by_contra hn
  have hlt : (B : ℕ∞) < S.encard := lt_of_not_ge hn
  have hsucc : ((B + 1 : ℕ) : ℕ∞) ≤ S.encard := by
    simpa only [Nat.cast_add, Nat.cast_one] using ENat.natCast_add_one_le_iff.mpr hlt
  obtain ⟨T, hTS, hT⟩ := Set.exists_subset_encard_eq hsucc
  have hfin : T.Finite := Set.finite_of_encard_eq_coe hT
  have hle : hfin.toFinset.card ≤ B := h hfin.toFinset (by
    intro x hx
    exact hTS (hfin.mem_toFinset.mp hx))
  have hcount : hfin.toFinset.card = B + 1 := by
    exact ENat.natCast_inj.mp (hfin.encard_eq_coe_toFinset_card.symm.trans hT)
  rw [hcount] at hle
  exact Nat.not_succ_le_self B hle

end Hilbert16.Blueprint
