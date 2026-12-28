import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticGraphs
import Hilbert16.ScalarSubdivision.CoefficientStrata
/-! # Degree and support control on regular coefficient strata -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

variable {n N : ℕ} {B : Set (Space n)} {P : Space n → Polynomial ℝ}

theorem coefficientStratum_support_eq
    (hdegree : ∀ x ∈ B, (P x).natDegree ≤ N)
    (S : RegularCoefficientStrata B (fun (i : Fin (N + 1)) x => (P x).coeff i.val))
    (j : Fin S.count) (x y : Space n) (hx : x ∈ S.base j) (hy : y ∈ S.base j) :
    (P x).support = (P y).support := by
  classical
  ext k
  simp only [Polynomial.mem_support_iff]
  by_cases hk : k ≤ N
  · let i : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    rcases S.zero_or_nonzero j i with h | h
    · have hx0 : (P x).coeff k = 0 := h x hx
      have hy0 : (P y).coeff k = 0 := h y hy
      simp only [hx0, hy0]
    · exact iff_of_true (h x hx) (h y hy)
  · have hx0 := Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (hdegree x (S.subset j hx)) (Nat.lt_of_not_ge hk))
    have hy0 := Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (hdegree y (S.subset j hy)) (Nat.lt_of_not_ge hk))
    simp only [hx0, hy0]

theorem coefficientStratum_degree_eq
    (hdegree : ∀ x ∈ B, (P x).natDegree ≤ N)
    (S : RegularCoefficientStrata B (fun (i : Fin (N + 1)) x => (P x).coeff i.val))
    (j : Fin S.count) (x y : Space n) (hx : x ∈ S.base j) (hy : y ∈ S.base j) :
    (P x).natDegree = (P y).natDegree := by
  unfold Polynomial.natDegree Polynomial.degree
  rw [coefficientStratum_support_eq hdegree S j x y hx hy]

theorem coefficientStratum_zero_iff
    (hdegree : ∀ x ∈ B, (P x).natDegree ≤ N)
    (S : RegularCoefficientStrata B (fun (i : Fin (N + 1)) x => (P x).coeff i.val))
    (j : Fin S.count) (x y : Space n) (hx : x ∈ S.base j) (hy : y ∈ S.base j) :
    P x = 0 ↔ P y = 0 := by
  rw [← Polynomial.support_eq_empty, ← Polynomial.support_eq_empty,
    coefficientStratum_support_eq hdegree S j x y hx hy]

/-- Identically zero numerators form whole strata. Nonzero strata retain
fixed support and degree before coefficient ratios are introduced.
Source: 09-subdivision.tex:164–186. -/
theorem coefficientStratum_zero_or_nonzero
    (hdegree : ∀ x ∈ B, (P x).natDegree ≤ N)
    (S : RegularCoefficientStrata B (fun (i : Fin (N + 1)) x => (P x).coeff i.val))
    (j : Fin S.count) :
    (∀ x ∈ S.base j, P x = 0) ∨ (∀ x ∈ S.base j, P x ≠ 0) := by
  classical
  obtain ⟨v, hv⟩ := analyticCell_nonempty (S.baseCell j)
  by_cases hz : P v = 0
  · exact Or.inl (fun x hx => (coefficientStratum_zero_iff hdegree S j x v hx hv).mpr hz)
  · exact Or.inr (fun x hx hzero => hz
      ((coefficientStratum_zero_iff hdegree S j x v hx hv).mp hzero))

#print axioms coefficientStratum_support_eq
#print axioms coefficientStratum_zero_or_nonzero

end Hilbert16.ScalarSubdivision
