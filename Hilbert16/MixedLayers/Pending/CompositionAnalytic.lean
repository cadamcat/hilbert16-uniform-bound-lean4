import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.CompositionCongr
/-!
# Analytic dependence of state compositions
-/

noncomputable section

namespace Hilbert16.MixedLayers

open MvPolynomial Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem analyticOnNhd_coeff_finiteFastPolynomial_local {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Set E} (N : ℕ)
    (c : (Fin n → ℕ) → E → ℂ) (hc : ∀ ν, AnalyticOnNhd ℂ (c ν) V)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x => (finiteFastPolynomial N (fun ν => c ν x)).coeff m) V := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ ν ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
          (fun ν => (∑ i, (ν i).val) ≤ N),
        fun x => if Finsupp.equivFunOnFinite.symm (fun i => (ν i).val) = m
          then c (fun i => (ν i).val) x else 0) V := by
    apply Finset.analyticOnNhd_sum
    intro ν hν
    by_cases h : Finsupp.equivFunOnFinite.symm (fun i => (ν i).val) = m
    · simpa [h] using hc (fun i => (ν i).val)
    · simpa [h] using (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) V)
  simpa only [finiteFastPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    ← Finset.sum_fn] using hsum

private theorem analyticOnNhd_coeff_mul_family_local {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Set E}
    (P Q : E → MvPolynomial (Fin n) ℂ)
    (hP : ∀ k, AnalyticOnNhd ℂ (fun x => (P x).coeff k) V)
    (hQ : ∀ k, AnalyticOnNhd ℂ (fun x => (Q x).coeff k) V)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x => (P x * Q x).coeff m) V := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        fun x => (P x).coeff p.1 * (Q x).coeff p.2) V := by
    apply Finset.analyticOnNhd_sum
    intro p hp
    exact (hP p.1).mul (hQ p.2)
  simpa only [← Finset.sum_fn, MvPolynomial.coeff_mul] using hsum

private theorem eval₂Hom_fastLast_monomial {n : ℕ}
    (P : MvPolynomial (Fin n) ℂ) (g : Fin (n + 1) → MvPolynomial (Fin n) ℂ)
    (hg : ∀ i, g (Fin.castSucc i) = MvPolynomial.X i)
    (hlast : g (Fin.last n) = P) (ν : Fin (n + 1) →₀ ℕ) (c : ℂ) :
    MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial ν c) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))) c *
        P ^ ν (Fin.last n) := by
  classical
  let fast := Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))
  have hmon : MvPolynomial.monomial fast c =
      MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i) := by
    rw [MvPolynomial.monomial_eq]
    rw [Finsupp.prod_fintype fast (fun i e => MvPolynomial.X i ^ e) (by intro i; simp)]
    simp [fast, Finsupp.equivFunOnFinite]
  calc
    MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial ν c) =
        MvPolynomial.C c * (∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i)) *
          P ^ ν (Fin.last n) := by
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
      rw [Finsupp.prod_fintype ν (fun i e => g i ^ e) (by intro i; simp)]
      rw [Fin.prod_univ_castSucc]
      simp only [hg, hlast]
      ac_rfl
    _ = MvPolynomial.monomial fast c * P ^ ν (Fin.last n) := by rw [← hmon]

private theorem analyticOnNhd_coeff_eval₂_fastLast_local {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Set E} (N : ℕ)
    (w : (Fin (n + 1) → ℕ) → E → ℂ) (τ : (Fin n → ℕ) → E → ℂ)
    (hw : ∀ ν, AnalyticOnNhd ℂ (w ν) V) (hτ : ∀ ν, AnalyticOnNhd ℂ (τ ν) V)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ
      (fun x =>
        let P := finiteFastPolynomial N (fun ν => τ ν x)
        let g := fun i : Fin (n + 1) =>
          if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
        (MvPolynomial.eval₂Hom MvPolynomial.C g
          (finiteFastPolynomial N (fun ν => w ν x))).coeff m) V := by
  classical
  let P : E → MvPolynomial (Fin n) ℂ := fun x =>
    finiteFastPolynomial N (fun ν => τ ν x)
  have hP : ∀ k, AnalyticOnNhd ℂ (fun x => (P x).coeff k) V := by
    intro k
    exact analyticOnNhd_coeff_finiteFastPolynomial_local N τ hτ k
  have hpow : ∀ j k, AnalyticOnNhd ℂ (fun x => ((P x) ^ j).coeff k) V := by
    intro j
    induction j with
    | zero =>
        intro k
        simpa using (analyticOnNhd_const :
          AnalyticOnNhd ℂ (fun _ : E => ((1 : MvPolynomial (Fin n) ℂ).coeff k)) V)
    | succ j ih =>
        intro k
        simpa only [pow_succ] using
          (analyticOnNhd_coeff_mul_family_local (fun x => (P x) ^ j) P ih hP k)
  let s : Finset (Fin (n + 1) → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
      (fun ν => (∑ i, (ν i).val) ≤ N)
  let g : E → Fin (n + 1) → MvPolynomial (Fin n) ℂ := fun x i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P x
  have hg (x : E) (i : Fin n) : g x (Fin.castSucc i) = MvPolynomial.X i := by
    simp [g]
  have hlast (x : E) : g x (Fin.last n) = P x := by
    simp [g]
  have hterm (ν : Fin (n + 1) → ℕ) : AnalyticOnNhd ℂ
      (fun x =>
        (MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) (w ν x))).coeff m) V := by
    let fast := Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))
    have hmono : ∀ k, AnalyticOnNhd ℂ
        (fun x => (MvPolynomial.monomial fast (w ν x)).coeff k) V := by
      intro k
      by_cases hk : fast = k
      · simpa [hk] using hw ν
      · simpa [hk] using (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) V)
    have heval : ∀ x,
        MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) (w ν x)) =
        MvPolynomial.monomial fast (w ν x) * (P x) ^ ν (Fin.last n) := by
      intro x
      simpa [fast] using
        (eval₂Hom_fastLast_monomial (P x) (g x) (hg x) (hlast x)
          (Finsupp.equivFunOnFinite.symm ν) (w ν x))
    have hmul := analyticOnNhd_coeff_mul_family_local
      (fun x => MvPolynomial.monomial fast (w ν x))
      (fun x => (P x) ^ ν (Fin.last n)) hmono (hpow _ ) m
    simpa only [← heval] using hmul
  have hsum : AnalyticOnNhd ℂ
      (fun x => (MvPolynomial.eval₂Hom MvPolynomial.C (g x)
        (finiteFastPolynomial N (fun ν => w ν x))).coeff m) V := by
    change AnalyticOnNhd ℂ
      (fun x =>
        (MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (∑ ν ∈ s, MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm (fun i => (ν i).val))
            (w (fun i => (ν i).val) x))).coeff m) V
    simp only [map_sum, MvPolynomial.coeff_sum, ← Finset.sum_fn]
    apply Finset.analyticOnNhd_sum
    intro ν hν
    exact hterm (fun i => (ν i).val)
  simpa only [P, g] using hsum

/- Proof sketch. By `mixedStateComposition_congr` (pointwise in `x`) replace `φ x` by
`fun ν => if ν ≤ μ then φ x ν else 0` and `F x` by
`fun κ => if κ ≤ μ then F x κ else fun _ => 0` (the Taylor rows at `κ ≤ μ` are unchanged;
`iteratedDeriv` of the zero function is zero); now every Taylor coefficient and every
substituted coefficient is analytic. Unfold `mixedStateComposition`,
`mixedStateTaylorPolynomial`, `finiteFastPolynomial`: the result is the coefficient at `μ`
of `eval₂Hom C g (∑ monomials with analytic coefficients)`, where `g` sends fast variables to
`X i` and the last variable to a finite polynomial with analytic coefficients. Coefficients
of `C`, `X i`, sums, products and powers of such polynomials are analytic
(`MvPolynomial.coeff_add`, `coeff_mul` as finite sums of products, `coeff_C`, `coeff_X'`,
induction on `pow`); `map_sum`/`eval₂Hom_monomial` reduce to these. Compare
`Hilbert16.OneRateLayers.analyticOnNhd_coeff_eval₂_lastSubst`. -/
/-- A coefficient of a state composition with analytically varying Taylor rows
and substituted coefficients is analytic. -/
theorem analyticOnNhd_mixedStateComposition (S : MixedSpec) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set E} {F : E → MixedFastIndex S → ℂ → ℂ}
    {φ : E → MixedFastIndex S → ℂ} {μ : MixedFastIndex S}
    (hF : ∀ κ, κ ≤ μ → ∀ j, AnalyticOnNhd ℂ (fun x => iteratedDeriv j (F x κ) 0) U)
    (hφ : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (fun x => φ x ν) U) :
    AnalyticOnNhd ℂ (fun x => mixedStateComposition S (F x) (φ x) μ) U := by
  classical
  let F₀ : E → MixedFastIndex S → ℂ → ℂ := fun x κ v => if κ ≤ μ then F x κ v else 0
  let φ₀ : E → MixedFastIndex S → ℂ := fun x ν => if ν ≤ μ then φ x ν else 0
  have hF₀ : ∀ κ j, AnalyticOnNhd ℂ
      (fun x => iteratedDeriv j (F₀ x κ) 0) U := by
    intro κ j
    by_cases hκ : κ ≤ μ
    · simpa [F₀, hκ] using hF κ hκ j
    · simpa [F₀, hκ] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  have hφ₀ : ∀ ν, AnalyticOnNhd ℂ (φ₀ · ν) U := by
    intro ν
    by_cases hν : ν ≤ μ
    · simpa [φ₀, hν] using hφ ν hν
    · simpa [φ₀, hν] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  have hred : AnalyticOnNhd ℂ
      (fun x => mixedStateComposition S (F₀ x) (φ₀ x) μ) U := by
    let n := S.left.count + S.right.count
    let N := additiveFastDegree μ
    have hw : ∀ ν : Fin (n + 1) → ℕ,
        AnalyticOnNhd ℂ
          (fun x => iteratedDeriv (ν (Fin.last n))
            (F₀ x (fun i => ν (Fin.castAdd 1 i))) 0 /
              ((ν (Fin.last n)).factorial : ℂ)) U := by
      intro ν
      exact (hF₀ (fun i => ν (Fin.castAdd 1 i)) (ν (Fin.last n))).div_const
        (c := ((ν (Fin.last n)).factorial : ℂ))
    have hτ : ∀ ν : Fin n → ℕ, AnalyticOnNhd ℂ (φ₀ · ν) U := by
      intro ν
      exact hφ₀ ν
    have h := analyticOnNhd_coeff_eval₂_fastLast_local N
      (fun ν x => iteratedDeriv (ν (Fin.last n))
        (F₀ x (fun i => ν (Fin.castAdd 1 i))) 0 /
          ((ν (Fin.last n)).factorial : ℂ))
      (fun ν x => φ₀ x ν) hw hτ (Finsupp.equivFunOnFinite.symm μ)
    simpa [mixedStateComposition, mixedStateTaylorPolynomial, n, N] using h
  have hcongr (x : E) :
      mixedStateComposition S (F x) (φ x) μ =
        mixedStateComposition S (F₀ x) (φ₀ x) μ := by
    apply mixedStateComposition_congr
    · intro κ hκ j
      simp [F₀, hκ]
    · intro ν hν
      simp [φ₀, hν]
  rw [show (fun x => mixedStateComposition S (F x) (φ x) μ) =
      (fun x => mixedStateComposition S (F₀ x) (φ₀ x) μ) from funext hcongr]
  exact hred

end Hilbert16.MixedLayers
