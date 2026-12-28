import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
/-!
# Locality of finite analytic operations
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination

private theorem mvPolynomial_pow_coeff_congr {n : ℕ}
    (P Q : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ)
    (h : ∀ k, k ≤ m → P.coeff k = Q.coeff k) :
    ∀ j k, k ≤ m → (P ^ j).coeff k = (Q ^ j).coeff k := by
  intro j
  induction j with
  | zero => intro k hk; simp
  | succ j ih =>
      intro k hk
      rw [pow_succ, MvPolynomial.coeff_mul, pow_succ, MvPolynomial.coeff_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hsum : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have h₁ : x.1 ≤ k := by
        rw [Finsupp.le_def]
        intro i
        have hi := congrArg (fun e : (Fin n →₀ ℕ) => e i) hsum
        simp only [Finsupp.add_apply] at hi
        omega
      have h₂ : x.2 ≤ k := by
        rw [Finsupp.le_def]
        intro i
        have hi := congrArg (fun e : (Fin n →₀ ℕ) => e i) hsum
        simp only [Finsupp.add_apply] at hi
        omega
      rw [ih x.1 (h₁.trans hk), h x.2 (h₂.trans hk)]

/- Proof sketch. Unfold `mixedCoefficientAnalytic`; `a 0 = a' 0` (`0 ≤ μ`), so the
Taylor coefficients `iteratedDeriv j f (a 0) / j!` agree. The coefficient at `μ` of a sum of
`C r * P ^ j` with `P = finiteFastPolynomial N a - C (a 0)` only reads coefficients of `P`
at indices `≤ μ` (induction on `j` with `MvPolynomial.coeff_mul`: every antidiagonal pair
of `μ` is `≤ μ`), and these agree by `finiteFastPolynomial_coeff` and `ha`. A convenient
form: prove `∀ j, ∀ ν ≤ μ, (P ^ j).coeff ν = (P' ^ j).coeff ν` by induction on `j`. -/
/-- A coefficient of a finite analytic operation only reads smaller indices. -/
theorem mixedCoefficientAnalytic_congr {n : ℕ} (f : ℂ → ℂ) {a a' : (Fin n → ℕ) → ℂ}
    {μ : Fin n → ℕ} (ha : ∀ ν, ν ≤ μ → a ν = a' ν) :
    mixedCoefficientAnalytic f a μ = mixedCoefficientAnalytic f a' μ := by
  let N := additiveFastDegree μ
  let m := Finsupp.equivFunOnFinite.symm μ
  let P := finiteFastPolynomial N a - MvPolynomial.C (a 0)
  let P' := finiteFastPolynomial N a' - MvPolynomial.C (a' 0)
  have hzero : a 0 = a' 0 := ha 0 (by intro i; exact Nat.zero_le _)
  have hP : ∀ k : Fin n →₀ ℕ, k ≤ m → P.coeff k = P'.coeff k := by
    intro k hk
    have hkcoord : ∀ i, k i ≤ μ i := by
      intro i
      have hi := (Finsupp.le_def.mp hk) i
      simpa [m] using hi
    have hkdeg : (∑ i : Fin n, k i) ≤ N := by
      calc
        (∑ i : Fin n, k i) ≤ ∑ i : Fin n, μ i :=
          Finset.sum_le_sum fun i _ => hkcoord i
        _ = N := rfl
    have hka := ha (fun i => k i) hkcoord
    change MvPolynomial.lcoeff ℂ k (finiteFastPolynomial N a - MvPolynomial.C (a 0)) =
      MvPolynomial.lcoeff ℂ k (finiteFastPolynomial N a' - MvPolynomial.C (a' 0))
    rw [map_sub, map_sub]
    change (finiteFastPolynomial N a).coeff k - (MvPolynomial.C (a 0)).coeff k =
      (finiteFastPolynomial N a').coeff k - (MvPolynomial.C (a' 0)).coeff k
    rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff,
      Hilbert16.OneRateLayers.finiteFastPolynomial_coeff,
      MvPolynomial.coeff_C, MvPolynomial.coeff_C]
    simp only [if_pos hkdeg]
    rw [hka, hzero]
  have hPpow (j : ℕ) : (P ^ j).coeff m = (P' ^ j).coeff m :=
    mvPolynomial_pow_coeff_congr P P' m hP j m le_rfl
  change (∑ j ∈ Finset.range (N + 1),
      MvPolynomial.C (iteratedDeriv j f (a 0) / (j.factorial : ℂ)) * P ^ j).coeff m =
    (∑ j ∈ Finset.range (N + 1),
      MvPolynomial.C (iteratedDeriv j f (a' 0) / (j.factorial : ℂ)) * P' ^ j).coeff m
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, hzero, hPpow j]

end Hilbert16.MixedLayers
