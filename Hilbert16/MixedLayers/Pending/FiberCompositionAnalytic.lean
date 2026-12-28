import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateTaylorPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.FiberCompositionCongr
/-!
# Analytic dependence of fiber compositions
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open MvPolynomial

private theorem analyticOnNhd_coeff_mul {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (p q : E → MvPolynomial (Fin n) ℂ)
    (hp : ∀ k, AnalyticOnNhd ℂ (fun x => (p x).coeff k) U)
    (hq : ∀ k, AnalyticOnNhd ℂ (fun x => (q x).coeff k) U)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x => (p x * q x).coeff m) U := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ a ∈ Finset.HasAntidiagonal.antidiagonal m,
        fun x => (p x).coeff a.1 * (q x).coeff a.2) U := by
    apply Finset.analyticOnNhd_sum
    intro a ha
    exact (hp a.1).mul (hq a.2)
  simpa only [← Finset.sum_fn, MvPolynomial.coeff_mul] using hsum

private theorem analyticOnNhd_coeff_pow {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (p : E → MvPolynomial (Fin n) ℂ)
    (hp : ∀ k, AnalyticOnNhd ℂ (fun x => (p x).coeff k) U) (r : ℕ) :
    ∀ m, AnalyticOnNhd ℂ (fun x => (p x ^ r).coeff m) U := by
  classical
  induction r with
  | zero =>
      intro m
      simpa using (analyticOnNhd_const :
        AnalyticOnNhd ℂ (fun _ : E => ((1 : MvPolynomial (Fin n) ℂ).coeff m)) U)
  | succ r ih =>
      intro m
      simpa only [pow_succ] using
        analyticOnNhd_coeff_mul (fun x => p x ^ r) p (fun k => ih k) hp m

private theorem analyticOnNhd_coeff_finiteFastPolynomial {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (N : ℕ)
    (c : (Fin n → ℕ) → E → ℂ) (hc : ∀ ν, AnalyticOnNhd ℂ (c ν) U)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x => (finiteFastPolynomial N (fun ν => c ν x)).coeff m) U := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
          (fun μ => (∑ i, (μ i).val) ≤ N),
        fun x => if Finsupp.equivFunOnFinite.symm (fun i => (μ i).val) = m
          then c (fun i => (μ i).val) x else 0) U := by
    apply Finset.analyticOnNhd_sum
    intro μ hμ
    by_cases h : Finsupp.equivFunOnFinite.symm (fun i => (μ i).val) = m
    · simpa [h] using hc (fun i => (μ i).val)
    · simpa [h] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  simpa only [finiteFastPolynomial, coeff_sum, coeff_monomial, ← Finset.sum_fn] using hsum

private theorem analyticOnNhd_coeff_eval₂_lastSubst {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (N N' : ℕ)
    (w τ : (Fin (n + 1) → ℕ) → E → ℂ)
    (hw : ∀ ν, AnalyticOnNhd ℂ (w ν) U)
    (hτ : ∀ ν, AnalyticOnNhd ℂ (τ ν) U)
    (m : Fin (n + 1) →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x =>
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, Nat.lt_succ_of_lt h⟩
          else finiteFastPolynomial N' (fun ν => τ ν x))
        (finiteFastPolynomial N (fun ν => w ν x))).coeff m) U := by
  classical
  let P : E → MvPolynomial (Fin (n + 1)) ℂ :=
    fun x => finiteFastPolynomial N' (fun ν => τ ν x)
  let g : E → Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := fun x i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, Nat.lt_succ_of_lt h⟩ else P x
  have hP : ∀ k, AnalyticOnNhd ℂ (fun x => (P x).coeff k) U := by
    intro k
    exact analyticOnNhd_coeff_finiteFastPolynomial N' (fun ν => τ ν)
      (fun ν => hτ ν) k
  have hg : ∀ i k, AnalyticOnNhd ℂ (fun x => (g x i).coeff k) U := by
    intro i k
    by_cases h : i.val < n
    · simpa [g, h] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ
          (fun _ : E => (MvPolynomial.X ⟨i.val, Nat.lt_succ_of_lt h⟩ :
            MvPolynomial (Fin (n + 1)) ℂ).coeff k) U)
    · simpa [g, h] using hP k
  have hmon (e : Fin (n + 1) →₀ ℕ) (a : E → ℂ)
      (ha : AnalyticOnNhd ℂ a U) (k : Fin (n + 1) →₀ ℕ) :
      AnalyticOnNhd ℂ (fun x =>
        (MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (MvPolynomial.monomial e (a x))).coeff k) U := by
    have hprod : ∀ s : Finset (Fin (n + 1)), ∀ q : Fin (n + 1) →₀ ℕ,
        AnalyticOnNhd ℂ (fun x =>
          ((∏ i ∈ s, g x i ^ e i).coeff q)) U := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro q
          simpa using (analyticOnNhd_const : AnalyticOnNhd ℂ
            (fun _ : E => ((1 : MvPolynomial (Fin (n + 1)) ℂ).coeff q)) U)
      | @insert i s his ih =>
          intro q
          simpa only [Finset.prod_insert his] using
            analyticOnNhd_coeff_mul (fun x => g x i ^ e i)
            (fun x => ∏ j ∈ s, g x j ^ e j)
            (analyticOnNhd_coeff_pow (fun x => g x i) (hg i) (e i))
            (fun q => ih q) q
    have hprod' : AnalyticOnNhd ℂ
        (fun x => (e.prod fun i r => g x i ^ r).coeff k) U := by
      simpa [Finsupp.prod] using hprod e.support k
    simp only [eval₂Hom_monomial, coeff_C_mul]
    exact ha.mul hprod'
  have hsum : AnalyticOnNhd ℂ (fun x =>
      (MvPolynomial.eval₂Hom MvPolynomial.C (g x)
        (finiteFastPolynomial N (fun ν => w ν x))).coeff m) U := by
    simp only [finiteFastPolynomial, map_sum, coeff_sum, ← Finset.sum_fn]
    apply Finset.analyticOnNhd_sum
    intro ν hν
    exact hmon (Finsupp.equivFunOnFinite.symm (fun i => (ν i).val))
      (fun x => w (fun i => (ν i).val) x)
      (hw (fun i => (ν i).val)) m
  simpa [P, g] using hsum

/- Proof sketch. As for `analyticOnNhd_mixedStateComposition`: by
`mixedFiberComposition_congr` (pointwise) zero all Taylor rows `κ ≰ μ`, graph coefficients
`ν ≰ μ` and fibers outside `1 ≤ k ≤ m`, `ν ≤ μ`; then unfold `mixedFiberComposition`,
`mixedFiberPolynomial`, `mixedStateTaylorPolynomial`, `finiteFastPolynomial`: the value is a
coefficient of `eval₂Hom C g` of a finite sum of monomials with analytic coefficients, where
`g` keeps the fast variables and sends the last one to a finite polynomial with analytic
coefficients. Coefficients of `C`, `X`, sums, products and powers of such polynomials are
analytic (`coeff_add`, `coeff_mul`, `coeff_C`, `coeff_X'`, induction). -/
/-- A coefficient of a fiber composition with analytically varying Taylor rows,
graph coefficients and fibers is analytic. -/
theorem analyticOnNhd_mixedFiberComposition (S : MixedSpec) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set E} {F : E → MixedFastIndex S → ℂ → ℂ}
    {φ : E → MixedFastIndex S → ℂ} {t : E → ℕ → MixedFastIndex S → ℂ} {m : ℕ}
    {μ : MixedFastIndex S}
    (hF : ∀ κ, κ ≤ μ → ∀ j, AnalyticOnNhd ℂ (fun x => iteratedDeriv j (F x κ) 0) U)
    (hφ : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (fun x => φ x ν) U)
    (ht : ∀ k, 1 ≤ k → k ≤ m → ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (fun x => t x k ν) U) :
    AnalyticOnNhd ℂ (fun x => mixedFiberComposition S (F x) (φ x) (t x) m μ) U := by
  classical
  let F₀ : E → MixedFastIndex S → ℂ → ℂ := fun x κ v =>
    if κ ≤ μ then F x κ v else 0
  let φ₀ : E → MixedFastIndex S → ℂ := fun x ν =>
    if ν ≤ μ then φ x ν else 0
  let t₀ : E → ℕ → MixedFastIndex S → ℂ := fun x k ν =>
    if 1 ≤ k ∧ k ≤ m ∧ ν ≤ μ then t x k ν else 0
  have hcongr :
      (fun x => mixedFiberComposition S (F x) (φ x) (t x) m μ) =
        (fun x => mixedFiberComposition S (F₀ x) (φ₀ x) (t₀ x) m μ) := by
    funext x
    apply mixedFiberComposition_congr
    · intro κ hκ j
      simp [F₀, hκ]
    · intro ν hν
      simp [φ₀, hν]
    · intro k hk₁ hkm ν hν
      simp [t₀, hk₁, hkm, hν]
  rw [hcongr]
  let n := S.left.count + S.right.count
  let N := m + additiveFastDegree μ
  let w : (Fin (n + 1) → ℕ) → E → ℂ := fun ν x =>
    let κ : MixedFastIndex S := fun i => ν (Fin.castAdd 1 i)
    let j := ν (Fin.last n)
    iteratedDeriv j (F₀ x κ) 0 / (j.factorial : ℂ)
  let τ : (Fin (n + 1) → ℕ) → E → ℂ := fun ν x =>
    let κ : MixedFastIndex S := fun i => ν (Fin.castAdd 1 i)
    let k := ν (Fin.last n)
    if k = 0 then φ₀ x κ else t₀ x k κ
  have hw : ∀ ν, AnalyticOnNhd ℂ (w ν) U := by
    intro ν
    let κ : MixedFastIndex S := fun i => ν (Fin.castAdd 1 i)
    let j := ν (Fin.last n)
    by_cases hκ : κ ≤ μ
    · have hc : AnalyticOnNhd ℂ (fun _ : E => ((j.factorial : ℂ)⁻¹)) U :=
        analyticOnNhd_const
      simpa [w, κ, j, F₀, hκ, div_eq_mul_inv] using (hF κ hκ j).mul hc
    · have hc : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U := analyticOnNhd_const
      simpa [w, κ, j, F₀, hκ, div_eq_mul_inv] using hc
  have hτ : ∀ ν, AnalyticOnNhd ℂ (τ ν) U := by
    intro ν
    let κ : MixedFastIndex S := fun i => ν (Fin.castAdd 1 i)
    let k := ν (Fin.last n)
    by_cases hk : k = 0
    · by_cases hκ : κ ≤ μ
      · simpa [τ, κ, k, φ₀, t₀, hk, hκ] using hφ κ hκ
      · simpa [τ, κ, k, φ₀, t₀, hk, hκ] using
          (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
    · have hk₁ : 1 ≤ k := by omega
      by_cases hkm : k ≤ m
      · by_cases hκ : κ ≤ μ
        · simpa [τ, κ, k, φ₀, t₀, hk, hk₁, hkm, hκ] using ht k hk₁ hkm κ hκ
        · simpa [τ, κ, k, φ₀, t₀, hk, hk₁, hkm, hκ] using
            (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
      · simpa [τ, κ, k, φ₀, t₀, hk, hk₁, hkm] using
          (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  have hmain := analyticOnNhd_coeff_eval₂_lastSubst N N w τ hw hτ
    (Finsupp.equivFunOnFinite.symm (Fin.append μ (fun _ : Fin 1 => m)))
  simpa [mixedFiberComposition, mixedFiberPolynomial, mixedStateTaylorPolynomial,
    n, N, w, τ] using hmain

end Hilbert16.MixedLayers
