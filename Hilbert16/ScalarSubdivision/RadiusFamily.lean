import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.RadiusDefinability
import Hilbert16.ScalarSubdivision.RadiusList
/-! # A fixed finite family containing every pole and balance radius -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

abbrev RadiusIndex (q N : ℕ) :=
  Fin q ⊕ {lr : Fin (N + 1) × Fin (N + 1) // lr.1 < lr.2}

/-- Zero entries are retained as dormant functions; every positive radius
of the complete list occurs. Source: 09-subdivision.tex:174–204. -/
def radiusFamily {n q N : ℕ} (pole : Fin q → Space n → ℂ)
    (coefficient : Fin (N + 1) → Space n → ℝ) : RadiusIndex q N → Space n → ℝ
  | Sum.inl j => fun x => ‖pole j x‖
  | Sum.inr lr => fun x => balanceRadius (fun i => coefficient i x) lr.val

theorem radiusIndex_card (q N : ℕ) :
    Fintype.card (RadiusIndex q N) = q + N * (N + 1) / 2 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype,
    ← Finset.univ_product_univ, Finset.card_product_filter_lt]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel]
  rw [Nat.mul_comm]

theorem radiusFamily_definable {n q N : ℕ} {B : Set (Space n)}
    (pole : Fin q → Space n → ℂ) (coefficient : Fin (N + 1) → Space n → ℝ)
    (hre : ∀ j, GloballySubanalyticOn B (fun x => (pole j x).re))
    (him : ∀ j, GloballySubanalyticOn B (fun x => (pole j x).im))
    (hcoeff : ∀ j, GloballySubanalyticOn B (coefficient j)) (j : RadiusIndex q N) :
    GloballySubanalyticOn B (radiusFamily pole coefficient j) := by
  rcases j with j | ⟨⟨l, r⟩, hlr⟩
  · exact globallySubanalyticOn_complex_norm (hre j) (him j)
  · exact globallySubanalyticOn_balanceRadius coefficient hcoeff l r hlr

theorem radiusFamily_nonnegative {n q N : ℕ} (pole : Fin q → Space n → ℂ)
    (coefficient : Fin (N + 1) → Space n → ℝ) (j : RadiusIndex q N) (x : Space n) :
    0 ≤ radiusFamily pole coefficient j x := by
  rcases j with j | lr
  · exact norm_nonneg _
  · exact Real.rpow_nonneg (abs_nonneg _) _

theorem completeRadiusSet_family_covers {n q N : ℕ} (pole : Fin q → Space n → ℂ)
    (coefficient : Fin (N + 1) → Space n → ℝ) (x : Space n) (ρ : ℝ)
    (hρ : ρ ∈ completeRadiusSet (fun j => pole j x) (fun j => coefficient j x)) :
    ∃ j : RadiusIndex q N, radiusFamily pole coefficient j x = ρ := by
  classical
  rcases Finset.mem_union.mp hρ with h | h
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨Sum.inl j, rfl⟩
  · obtain ⟨lr, hlr, rfl⟩ := Finset.mem_image.mp h
    have horder : lr.1 < lr.2 := by
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hlr).1).2
    exact ⟨Sum.inr ⟨lr, horder⟩, rfl⟩

#print axioms radiusIndex_card
#print axioms radiusFamily_definable
#print axioms completeRadiusSet_family_covers

end Hilbert16.ScalarSubdivision
