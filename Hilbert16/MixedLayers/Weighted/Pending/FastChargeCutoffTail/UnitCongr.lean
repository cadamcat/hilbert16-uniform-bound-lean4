import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
/-!
# Finite analytic operations read only lower indices

The coefficient at `μ` of a finite analytic operation `f(a)` on a fast coefficient array depends only on the
coefficients at indices `ν ≤ μ` componentwise, since every exponent of a product of monomials is nonnegative.
Source: `08-mixed.tex:1041–1044` (a fixed degree uses only bounded charges).
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The coefficient of a difference is the difference of the coefficients. -/
private theorem coeff_sub_eq {n : ℕ} (p q : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ) :
    (p - q).coeff m = p.coeff m - q.coeff m := rfl

/-- Two polynomials with the same coefficients up to a bound `α₀` have powers with the same
coefficients up to `α₀`, since every antidiagonal pair of an exponent below `α₀` is below `α₀`. -/
private theorem coeff_pow_eq_of_le {n : ℕ} {P Q : MvPolynomial (Fin n) ℂ} {α₀ : Fin n →₀ ℕ}
    (hPQ : ∀ α ≤ α₀, P.coeff α = Q.coeff α) (j : ℕ) :
    ∀ α ≤ α₀, (P ^ j).coeff α = (Q ^ j).coeff α := by
  induction j with
  | zero =>
    intro α _
    simp only [pow_zero]
  | succ j ih =>
    intro α hα
    rw [pow_succ, pow_succ, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl ?_
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h1 : x.1 ≤ α := by
      rw [← hx]
      exact le_self_add
    have h2 : x.2 ≤ α := by
      rw [← hx]
      exact le_add_self
    rw [ih x.1 (h1.trans hα), hPQ x.2 (h2.trans hα)]

/-- Proof sketch. `a 0 = b 0` (`h 0 (zero_le _)`), so the scalars `iteratedDeriv j f (a 0) / j!` agree.
Unfold `mixedCoefficientAnalytic`; put `N := additiveFastDegree μ`, `α₀ := Finsupp.equivFunOnFinite.symm μ`,
`P_a := finiteFastPolynomial N a - C (a 0)`, `P_b` likewise. For `α ≤ α₀`,
`P_a.coeff α = P_b.coeff α` (`MvPolynomial.coeff_sub`, `MvPolynomial.coeff_C`,
`Hilbert16.OneRateLayers.finiteFastPolynomial_coeff`; the index `fun i => α i` is `≤ μ`). By induction on `j`,
`(P_a ^ j).coeff α = (P_b ^ j).coeff α` for all `α ≤ α₀` (`pow_succ`, `MvPolynomial.coeff_mul`: both parts of an
antidiagonal pair of `α` are `≤ α`). Conclude with `MvPolynomial.coeff_sum` and `MvPolynomial.coeff_C_mul`. -/
theorem mixedCoefficientAnalytic_congr_le {n : ℕ} (f : ℂ → ℂ) {a b : (Fin n → ℕ) → ℂ}
    {μ : Fin n → ℕ} (h : ∀ ν, ν ≤ μ → a ν = b ν) :
    mixedCoefficientAnalytic f a μ = mixedCoefficientAnalytic f b μ := by
  have h0 : a 0 = b 0 := h 0 zero_le
  have hPQ : ∀ α ≤ Finsupp.equivFunOnFinite.symm μ,
      (finiteFastPolynomial (additiveFastDegree μ) a - MvPolynomial.C (b 0)).coeff α =
        (finiteFastPolynomial (additiveFastDegree μ) b - MvPolynomial.C (b 0)).coeff α := by
    intro α hα
    have hαμ : ∀ i, α i ≤ μ i := fun i => hα i
    have hsum : ∑ i, α i ≤ additiveFastDegree μ :=
      Finset.sum_le_sum fun i _ => hαμ i
    rw [coeff_sub_eq, coeff_sub_eq,
      Hilbert16.OneRateLayers.finiteFastPolynomial_coeff,
      Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
    simp only [hsum, ↓reduceIte, h (fun i => α i) (fun i => hαμ i)]
  dsimp only [mixedCoefficientAnalytic]
  rw [h0, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [MvPolynomial.coeff_C_mul]
  congr 1
  exact coeff_pow_eq_of_le hPQ j _ le_rfl

end Hilbert16.MixedLayers
