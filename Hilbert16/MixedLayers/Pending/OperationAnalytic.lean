import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.MixedLayers.Pending.AnalyticCongr
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
/-!
# Analytic dependence of finite analytic operations
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination
open MvPolynomial

private theorem analyticOnNhd_coeff_pow {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set E} (p : E → MvPolynomial (Fin n) ℂ)
    (hp : ∀ k, AnalyticOnNhd ℂ (fun x => (p x).coeff k) U) :
    ∀ j k, AnalyticOnNhd ℂ (fun x => ((p x) ^ j).coeff k) U := by
  intro j
  induction j with
  | zero =>
      intro k
      by_cases hk : k = 0
      · subst k
        simpa [MvPolynomial.coeff_one] using
          (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (1 : ℂ)) U)
      · have hne : 0 ≠ k := fun h => hk h.symm
        simpa [MvPolynomial.coeff_one, hne] using
          (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  | succ j ih =>
      intro k
      have hsum : AnalyticOnNhd ℂ
          (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
            fun x => ((p x) ^ j).coeff q.1 * (p x).coeff q.2) U := by
        apply Finset.analyticOnNhd_sum
        intro q hq
        exact (ih q.1).mul (hp q.2)
      simpa only [pow_succ, ← Finset.sum_fn, MvPolynomial.coeff_mul] using hsum

private theorem mixedCoefficientAnalytic_congr_of_le {n : ℕ} (f : ℂ → ℂ)
    {a a' : (Fin n → ℕ) → ℂ} {μ : Fin n → ℕ}
    (ha : ∀ ν, ν ≤ μ → a ν = a' ν) :
    mixedCoefficientAnalytic f a μ = mixedCoefficientAnalytic f a' μ := by
  classical
  let N := additiveFastDegree μ
  let P : MvPolynomial (Fin n) ℂ :=
    finiteFastPolynomial N a - MvPolynomial.C (a 0)
  let P' : MvPolynomial (Fin n) ℂ :=
    finiteFastPolynomial N a' - MvPolynomial.C (a' 0)
  have ha0 : a 0 = a' 0 := ha 0 (fun i => Nat.zero_le _)
  have hP (m : Fin n →₀ ℕ) (hm : (fun i => m i) ≤ μ) :
      P.coeff m = P'.coeff m := by
    have hdegree : (∑ i, m i) ≤ N := by
      dsimp [N, additiveFastDegree]
      exact Finset.sum_le_sum fun i _ => hm i
    have hfast : (finiteFastPolynomial N a).coeff m = a (fun i => m i) := by
      rw [OneRateLayers.finiteFastPolynomial_coeff]
      simp [hdegree]
    have hfast' : (finiteFastPolynomial N a').coeff m = a' (fun i => m i) := by
      rw [OneRateLayers.finiteFastPolynomial_coeff]
      simp [hdegree]
    have ha'coeff : a (fun i => m i) = a' (fun i => m i) := ha _ hm
    dsimp [P, P']
    simp only [hfast, hfast', ha'coeff, ha0]
  have hpow : ∀ (j : ℕ) (m : Fin n →₀ ℕ), (fun i => m i) ≤ μ →
      (P ^ j).coeff m = (P' ^ j).coeff m := by
    intro j
    induction j with
    | zero =>
        intro m hm
        simp
    | succ j ih =>
        intro m hm
        rw [pow_succ, pow_succ, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
        apply Finset.sum_congr rfl
        intro q hq
        have hsum : q.1 + q.2 = m :=
          Finset.HasAntidiagonal.mem_antidiagonal.mp hq
        have hleft (i : Fin n) : q.1 i ≤ m i := by
          calc
            q.1 i ≤ q.1 i + q.2 i := Nat.le_add_right _ _
            _ = m i := by
              simpa only [Finsupp.add_apply] using
                congrArg (fun v : Fin n →₀ ℕ => v i) hsum
        have hright (i : Fin n) : q.2 i ≤ m i := by
          calc
            q.2 i ≤ q.1 i + q.2 i := Nat.le_add_left _ _
            _ = m i := by
              simpa only [Finsupp.add_apply] using
                congrArg (fun v : Fin n →₀ ℕ => v i) hsum
        rw [ih q.1 (fun i => (hleft i).trans (hm i)),
          hP q.2 (fun i => (hright i).trans (hm i))]
  let m := Finsupp.equivFunOnFinite.symm μ
  have hm : (fun i => m i) ≤ μ := by
    intro i
    simp [m, Finsupp.equivFunOnFinite]
  simp only [mixedCoefficientAnalytic, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hpow' :
      ((finiteFastPolynomial N a - MvPolynomial.C (a 0)) ^ j).coeff m =
        ((finiteFastPolynomial N a' - MvPolynomial.C (a' 0)) ^ j).coeff m := by
    simpa [P, P'] using hpow j m hm
  calc
    iteratedDeriv j f (a 0) / (j.factorial : ℂ) *
        ((finiteFastPolynomial N a - MvPolynomial.C (a 0)) ^ j).coeff m =
      iteratedDeriv j f (a' 0) / (j.factorial : ℂ) *
        ((finiteFastPolynomial N a - MvPolynomial.C (a 0)) ^ j).coeff m := by
          rw [ha0]
    _ = iteratedDeriv j f (a' 0) / (j.factorial : ℂ) *
        ((finiteFastPolynomial N a' - MvPolynomial.C (a' 0)) ^ j).coeff m := by
          rw [hpow']

/- Proof sketch. By `mixedCoefficientAnalytic_congr` replace `a ν x` by
`if ν ≤ μ then a ν x else 0` (pointwise in `x`). Unfold `mixedCoefficientAnalytic`: the
value is the coefficient at `μ` of `∑ j ∈ range (N + 1), C (iteratedDeriv j f (a 0 x) / j!) *
P x ^ j` with `P x = finiteFastPolynomial N (a · x) - C (a 0 x)`. Coefficients of `P x` are
analytic (`finiteFastPolynomial_coeff`, `coeff_sub`, `coeff_C`), hence so are those of its
powers (`coeff_mul` as finite sums of products, induction), and the scalars are analytic
by `hf` (divide by the constant `j!`). -/
/-- A coefficient of a finite analytic operation on an analytically varying
array is analytic when the derivatives of the operation at the constant
coefficient are. -/
theorem analyticOnNhd_mixedCoefficientAnalytic {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set E} (f : ℂ → ℂ) {a : (Fin n → ℕ) → E → ℂ} {μ : Fin n → ℕ}
    (ha : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (a ν) U)
    (hf : ∀ j, AnalyticOnNhd ℂ (fun x => iteratedDeriv j f (a 0 x)) U) :
    AnalyticOnNhd ℂ (fun x => mixedCoefficientAnalytic f (fun ν => a ν x) μ) U := by
  classical
  let b : (Fin n → ℕ) → E → ℂ := fun ν x => if ν ≤ μ then a ν x else 0
  have hb (ν : Fin n → ℕ) : AnalyticOnNhd ℂ (b ν) U := by
    by_cases hν : ν ≤ μ
    · simpa [b, hν] using ha ν hν
    · simpa [b, hν] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  have hz : (0 : Fin n → ℕ) ≤ μ := fun i => Nat.zero_le _
  have hb0 (x : E) : b 0 x = a 0 x := by simp [b, hz]
  have hcongr : (fun x => mixedCoefficientAnalytic f (fun ν => a ν x) μ) =
      (fun x => mixedCoefficientAnalytic f (fun ν => b ν x) μ) := by
    funext x
    apply mixedCoefficientAnalytic_congr_of_le
    intro ν hν
    simp [b, hν]
  rw [hcongr]
  let N := additiveFastDegree μ
  let k := Finsupp.equivFunOnFinite.symm μ
  let P : E → MvPolynomial (Fin n) ℂ := fun x =>
    finiteFastPolynomial N (fun ν => b ν x) - MvPolynomial.C (b 0 x)
  let r : ℕ → E → ℂ := fun j x =>
    iteratedDeriv j f (b 0 x) * (j.factorial : ℂ)⁻¹
  have hnum (j : ℕ) : AnalyticOnNhd ℂ (fun x => iteratedDeriv j f (b 0 x)) U := by
    have heq : (fun x => iteratedDeriv j f (b 0 x)) =
        (fun x => iteratedDeriv j f (a 0 x)) := by
      funext x
      rw [hb0]
    rw [heq]
    exact hf j
  have hr (j : ℕ) : AnalyticOnNhd ℂ (r j) U := by
    simpa [r, div_eq_mul_inv] using (hnum j).mul
      (analyticOnNhd_const : AnalyticOnNhd ℂ
        (fun _ : E => ((j.factorial : ℂ)⁻¹)) U)
  have hfast (m : Fin n →₀ ℕ) :
      AnalyticOnNhd ℂ
        (fun x => (finiteFastPolynomial N (fun ν => b ν x)).coeff m) U := by
    have heq : (fun x => (finiteFastPolynomial N (fun ν => b ν x)).coeff m) =
        (fun x => if ∑ i, m i ≤ N then b (fun i => m i) x else 0) := by
      funext x
      exact OneRateLayers.finiteFastPolynomial_coeff N (fun ν => b ν x) m
    rw [heq]
    by_cases hm : ∑ i, m i ≤ N
    · simpa [hm] using hb (fun i => m i)
    · simpa [hm] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  have hC (m : Fin n →₀ ℕ) :
      AnalyticOnNhd ℂ (fun x => (MvPolynomial.C (b 0 x)).coeff m) U := by
    by_cases hm : m = 0
    · subst m
      simpa using hb 0
    · have hne : 0 ≠ m := fun h => hm h.symm
      simpa [MvPolynomial.coeff_C, hne] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  have hP (m : Fin n →₀ ℕ) :
      AnalyticOnNhd ℂ (fun x => (P x).coeff m) U := by
    have heq : (fun x => (P x).coeff m) =
        (fun x => (finiteFastPolynomial N (fun ν => b ν x)).coeff m -
          (MvPolynomial.C (b 0 x)).coeff m) := by
      funext x
      dsimp [P]
    rw [heq]
    exact (hfast m).sub (hC m)
  have hPpow := analyticOnNhd_coeff_pow P hP
  have hterm (j : ℕ) :
      AnalyticOnNhd ℂ
        (fun x => (MvPolynomial.C (r j x) * (P x) ^ j).coeff k) U := by
    simpa only [MvPolynomial.coeff_C_mul] using (hr j).mul (hPpow j k)
  have hsum : AnalyticOnNhd ℂ
      (fun x => (∑ j ∈ Finset.range (N + 1),
        MvPolynomial.C (r j x) * (P x) ^ j).coeff k) U := by
    have hcoeff : AnalyticOnNhd ℂ
        (∑ j ∈ Finset.range (N + 1),
          fun x => (MvPolynomial.C (r j x) * (P x) ^ j).coeff k) U := by
      apply Finset.analyticOnNhd_sum
      intro j hj
      exact hterm j
    simpa only [← Finset.sum_fn, MvPolynomial.coeff_sum] using hcoeff
  change AnalyticOnNhd ℂ
    (fun x => mixedCoefficientAnalytic f (fun ν => b ν x) μ) U
  unfold mixedCoefficientAnalytic
  change AnalyticOnNhd ℂ
    (fun x => (∑ j ∈ Finset.range (N + 1),
      MvPolynomial.C (r j x) * (P x) ^ j).coeff k) U
  exact hsum

end Hilbert16.MixedLayers
