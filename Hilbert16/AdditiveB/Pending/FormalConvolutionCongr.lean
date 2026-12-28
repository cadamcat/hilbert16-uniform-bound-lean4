import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
/-! # The ring convolution coefficient of a degree uses only lower coefficients -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem ringFastPolynomial_coeff {R : Type*} [CommSemiring R] {n : ℕ}
    (N : ℕ) (c : (Fin n → ℕ) → R) (m : Fin n →₀ ℕ) :
    (ringFastPolynomial N c).coeff m = if ∑ i, m i ≤ N then c (fun i => m i) else 0 := by
  classical
  let S : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  let e (μ : Fin n → Fin (N + 1)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)
  change (∑ μ ∈ S, MvPolynomial.monomial (e μ) (c (fun i => (μ i).val))).coeff m = _
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hN : (∑ i, m i) ≤ N
  · rw [if_pos hN]
    have hmcoord (i : Fin n) : m i ≤ N := by
      calc
        m i ≤ ∑ j : Fin n, m j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
        _ ≤ N := hN
    let μm : Fin n → Fin (N + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hmcoord i)⟩
    have hmem : μm ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [μm] using hN
    have hexp : e μm = m := by
      ext i
      simp [e, μm, Finsupp.equivFunOnFinite]
    have huniq {μ : Fin n → Fin (N + 1)} (he : e μ = m) : μ = μm := by
      funext i
      apply Fin.ext
      have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
      simpa [e, Finsupp.equivFunOnFinite, μm] using hi
    rw [Finset.sum_eq_single μm]
    · simp [hexp, μm]
    · intro μ hμ hne
      have hnot : e μ ≠ m := fun he => hne (huniq he)
      simp [hnot]
    · intro hnot
      exact (hnot hmem).elim
  · rw [if_neg hN]
    apply Finset.sum_eq_zero
    intro μ hμ
    have hμN : (∑ i, (μ i).val) ≤ N := by
      simpa [S] using hμ
    have hnot : e μ ≠ m := by
      intro he
      have hcoord (i : Fin n) : (μ i).val = m i := by
        have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
        simpa [e, Finsupp.equivFunOnFinite] using hi
      have hsum : (∑ i : Fin n, (μ i).val) = ∑ i, m i :=
        Finset.sum_congr rfl (fun i _ => hcoord i)
      rw [hsum] at hμN
      exact hN hμN
    simp [hnot]

/- Proof sketch. `MvPolynomial.coeff_mul`: the coefficient of `Y^μ` in the product of the two cut
series is `∑_{ν + ν' = μ} a_ν b_{ν'}` (both indices have total degree `≤ N := |μ|`, so the cut keeps
them). If `|ν| = N` then `ν' = 0` and `b 0 = 0`; if `|ν'| = N` then `ν = 0` and `a 0 = 0`; otherwise
both degrees are `< N` and `hlowa`, `hlowb` apply. The same for the primed data. -/
/-- The coefficient of `μ` of a product of two fast series without constant terms depends only on
coefficients of smaller total degree. Source: `06-additive.tex:262–265`. -/
theorem ringConvolutionCoefficient_congr {R : Type*} [CommRing R] {n : ℕ}
    (a a' b b' : (Fin n → ℕ) → R) (μ : Fin n → ℕ)
    (ha0 : a 0 = 0) (ha0' : a' 0 = 0) (hb0 : b 0 = 0) (hb0' : b' 0 = 0)
    (hlowa : ∀ ν, additiveFastDegree ν < additiveFastDegree μ → a ν = a' ν)
    (hlowb : ∀ ν, additiveFastDegree ν < additiveFastDegree μ → b ν = b' ν) :
    ringConvolutionCoefficient a b μ = ringConvolutionCoefficient a' b' μ := by
  classical
  let N := additiveFastDegree μ
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  change (ringFastPolynomial N a * ringFastPolynomial N b).coeff m =
    (ringFastPolynomial N a' * ringFastPolynomial N b').coeff m
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro pq hpq
  rcases pq with ⟨p, q⟩
  have hpq' : p + q = m :=
    Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
  have hsum : ∀ i, p i + q i = μ i := by
    intro i
    have hi : (p + q) i = m i := by rw [hpq']
    rw [Finsupp.add_apply] at hi
    exact hi
  have hdeg_sum : additiveFastDegree (fun i => p i) + additiveFastDegree (fun i => q i) = N := by
    unfold additiveFastDegree
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hsum i)
  have hp_le : (∑ i, p i) ≤ N := by
    change additiveFastDegree (fun i => p i) ≤ N
    rw [← hdeg_sum]
    exact Nat.le_add_right _ _
  have hq_le : (∑ i, q i) ≤ N := by
    change additiveFastDegree (fun i => q i) ≤ N
    rw [← hdeg_sum]
    exact Nat.le_add_left _ _
  rw [ringFastPolynomial_coeff N a p, ringFastPolynomial_coeff N b q,
      ringFastPolynomial_coeff N a' p, ringFastPolynomial_coeff N b' q]
  rw [if_pos hp_le, if_pos hq_le, if_pos hp_le, if_pos hq_le]
  by_cases hpa : additiveFastDegree (fun i => p i) < N
  · by_cases hqb : additiveFastDegree (fun i => q i) < N
    · rw [hlowa (fun i => p i) hpa, hlowb (fun i => q i) hqb]
    · have hp0 : additiveFastDegree (fun i => p i) = 0 := by omega
      have hp_fun : (fun i => p i) = 0 := by
        funext i
        unfold additiveFastDegree at hp0
        exact (Finset.sum_eq_zero_iff.mp hp0) i (Finset.mem_univ i)
      rw [hp_fun, ha0, ha0', zero_mul, zero_mul]
  · have hq0 : additiveFastDegree (fun i => q i) = 0 := by omega
    have hq_fun : (fun i => q i) = 0 := by
      funext i
      unfold additiveFastDegree at hq0
      exact (Finset.sum_eq_zero_iff.mp hq0) i (Finset.mem_univ i)
    rw [hq_fun, hb0, hb0', mul_zero, mul_zero]

end Hilbert16.AdditiveB
