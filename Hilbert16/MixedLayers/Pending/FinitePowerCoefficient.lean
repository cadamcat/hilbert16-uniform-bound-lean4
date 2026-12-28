import Hilbert16.MixedLayers.SmallChargeDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

private lemma iteratedDeriv_const_mul_pow_zero (c : ℂ) (r q : ℕ) :
    iteratedDeriv q (fun h : ℂ => c * h ^ r) 0 =
      if q = r then c * (r.factorial : ℂ) else 0 := by
  rw [iteratedDeriv_const_mul c (ContDiffAt.of_le (by fun_prop) le_top),
    iteratedDeriv_fun_pow_zero]
  by_cases h : q = r <;> simp [h]

/-- Source: `08-mixed.tex:1166–1183`.

Differentiate the finite polynomial termwise. At0, the q-th normalized derivative of h^r is1 when r=q and0 otherwise. The finite sum therefore selects q exactly when q<=J. Polynomial.eval derivative identities or iteratedDeriv_pow give a short route. Constants: exact coefficient identity for every finite cutoff J, no convergence hypothesis. -/
theorem iteratedDeriv_finite_pow_sum_zero (a : ℕ → ℂ) (J q : ℕ) :
    iteratedDeriv q (fun h : ℂ => ∑ r ∈ Finset.range (J + 1), a r * h ^ r) 0 /
      (q.factorial : ℂ) = if q ≤ J then a q else 0 := by
  have hder :
      iteratedDeriv q (fun h : ℂ => ∑ r ∈ Finset.range (J + 1), a r * h ^ r) 0 =
        ∑ r ∈ Finset.range (J + 1),
          if q = r then a r * (r.factorial : ℂ) else 0 := by
    rw [iteratedDeriv_fun_sum (x := (0 : ℂ)) (n := q) (I := Finset.range (J + 1))
      (f := fun r (h : ℂ) => a r * h ^ r)
      (fun r _ => ContDiffAt.of_le (by fun_prop) le_top)]
    apply Finset.sum_congr rfl
    intro r hr
    exact iteratedDeriv_const_mul_pow_zero (a r) r q
  rw [hder]
  by_cases hq : q ≤ J
  · have hmem : q ∈ Finset.range (J + 1) := by
      exact Finset.mem_range.mpr (by omega)
    have hsum :
        (∑ r ∈ Finset.range (J + 1),
          if q = r then a r * (r.factorial : ℂ) else 0) =
          a q * (q.factorial : ℂ) := by
      rw [Finset.sum_eq_single q]
      · simp
      · intro r hr hrq
        have hqr : q ≠ r := fun h => hrq h.symm
        simp [hqr]
      · intro hnot
        exact (hnot hmem).elim
    rw [hsum]
    simp [hq, Nat.cast_ne_zero.mpr q.factorial_ne_zero]
  · have hsum :
        (∑ r ∈ Finset.range (J + 1),
          if q = r then a r * (r.factorial : ℂ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      have hrle : r ≤ J := by
        have := Finset.mem_range.mp hr
        omega
      have hqr : q ≠ r := by omega
      simp [hqr]
    rw [hsum]
    simp [hq]

end Hilbert16.MixedLayers
