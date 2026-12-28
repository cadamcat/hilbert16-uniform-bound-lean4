import Hilbert16.AdditiveB.ResidualParts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBCompositionCoefficient
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBDriftProduct
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveResidualCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.PrimitiveModels
/-! # The drift product of a degree uses only lower coefficients -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem finiteFastPolynomial_coeff {n : ℕ} (N : ℕ) (c : (Fin n → ℕ) → ℂ) (m : Fin n →₀ ℕ) :
    (finiteFastPolynomial N c).coeff m = if ∑ i, m i ≤ N then c (fun i => m i) else 0 := by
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

private lemma fastDegree_pos_of_ne_zero {n : ℕ} {ν : Fin n → ℕ} (h : ν ≠ 0) :
    0 < additiveFastDegree ν := by
  by_contra h0
  have heq : additiveFastDegree ν = 0 := Nat.le_zero.mp (not_lt.mp h0)
  have hall : ∀ i, ν i = 0 := by
    intro i
    have : ν i ≤ additiveFastDegree ν :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [heq] at this
    exact Nat.le_zero.mp this
  apply h
  funext i
  exact hall i

/- Proof sketch. `MvPolynomial.coeff_mul`: the coefficient is
`∑_{(a, b) ∈ antidiagonal μ'} (∂ᵤ t)_a(x) · c_b(x)`, restricted to `a, b` of degree `≤ N`
(`finiteFastPolynomial` keeps exactly the indices with all entries `≤ N` and sum `≤ N`, which
contains every index below `μ`). If `a = 0`: `deriv` of `t 0 = 0` and of `t' 0 = 0` is `0`.
If `b = 0`: `c 0 x = c' 0 x = 0`. Otherwise both `a` and `b` have degree `< N`; then
`t a = t' a` as functions (so their state derivatives agree) and `c b x = c' b x`. -/
/-- The drift product of `μ` depends only on coefficients of smaller total fast degree, when
neither the transformation nor the drift has a constant term.
Source: `06-additive.tex:262–272`. -/
theorem additiveBDriftProduct_congr (S : AdditiveBSpec) (t t' c c' : AdditiveResidualCoefficients S)
    (μ : AdditiveFastIndex S) (x : AdditiveBPoint S)
    (ht0 : t 0 = 0) (ht0' : t' 0 = 0) (hc0 : c 0 x = 0) (hc0' : c' 0 x = 0)
    (ht : ∀ ν, additiveFastDegree ν < additiveFastDegree μ → t ν = t' ν)
    (hc : ∀ ν, additiveFastDegree ν < additiveFastDegree μ → c ν x = c' ν x) :
    additiveBDriftProduct S t c μ x = additiveBDriftProduct S t' c' μ x := by
  classical
  unfold additiveBDriftProduct
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun pq hpq => ?_
  obtain ⟨p, q⟩ := pq
  have hpqEq : p + q = Finsupp.equivFunOnFinite.symm μ :=
    Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
  have hsum : ∀ i, p i + q i = μ i := by
    intro i
    rw [← Finsupp.add_apply, hpqEq]
    rfl
  have hp_le : ∀ i, p i ≤ μ i := fun i => by
    calc p i ≤ p i + q i := Nat.le_add_right (p i) (q i)
    _ = μ i := hsum i
  have hq_le : ∀ i, q i ≤ μ i := fun i => by
    calc q i ≤ p i + q i := Nat.le_add_left (q i) (p i)
    _ = μ i := hsum i
  have hpN : (∑ i, p i) ≤ additiveFastDegree μ := by
    unfold additiveFastDegree
    exact Finset.sum_le_sum fun i _ => hp_le i
  have hqN : (∑ i, q i) ≤ additiveFastDegree μ := by
    unfold additiveFastDegree
    exact Finset.sum_le_sum fun i _ => hq_le i
  have hsum_deg : additiveFastDegree (fun i => p i) + additiveFastDegree (fun i => q i) = additiveFastDegree μ := by
    unfold additiveFastDegree
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hsum i
  simp only [finiteFastPolynomial_coeff, if_pos hpN, if_pos hqN]
  by_cases hp0 : (fun i => p i) = 0
  · have hpt : (fun u => t (fun i => p i) (x.1, u)) = fun _ => (0 : ℂ) := by
      funext u
      have : (fun i => p i) = 0 := hp0
      rw [this, ht0]
      rfl
    have hderiv_t : deriv (fun u => t (fun i => p i) (x.1, u)) x.2 = 0 := by
      rw [hpt, deriv_const]
    have hpt' : (fun u => t' (fun i => p i) (x.1, u)) = fun _ => (0 : ℂ) := by
      funext u
      have : (fun i => p i) = 0 := hp0
      rw [this, ht0']
      rfl
    have hderiv_t' : deriv (fun u => t' (fun i => p i) (x.1, u)) x.2 = 0 := by
      rw [hpt', deriv_const]
    rw [hderiv_t, hderiv_t', zero_mul, zero_mul]
  · by_cases hq0 : (fun i => q i) = 0
    · have hqc : c (fun i => q i) x = 0 := by
        have : (fun i => q i) = 0 := hq0
        rw [this, hc0]
      have hqc' : c' (fun i => q i) x = 0 := by
        have : (fun i => q i) = 0 := hq0
        rw [this, hc0']
      rw [hqc, hqc', mul_zero, mul_zero]
    · have hp_deg_pos : 0 < additiveFastDegree (fun i => p i) := fastDegree_pos_of_ne_zero hp0
      have hq_deg_pos : 0 < additiveFastDegree (fun i => q i) := fastDegree_pos_of_ne_zero hq0
      have hp_lt : additiveFastDegree (fun i => p i) < additiveFastDegree μ := by omega
      have hq_lt : additiveFastDegree (fun i => q i) < additiveFastDegree μ := by omega
      have ht_eq : t (fun i => p i) = t' (fun i => p i) := ht (fun i => p i) hp_lt
      have hc_eq : c (fun i => q i) x = c' (fun i => q i) x := hc (fun i => q i) hq_lt
      have hderiv_eq : deriv (fun u => t (fun i => p i) (x.1, u)) x.2 = deriv (fun u => t' (fun i => p i) (x.1, u)) x.2 := by
        rw [ht_eq]
      rw [hderiv_eq, hc_eq]

end Hilbert16.AdditiveB
