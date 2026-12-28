import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.PrimitiveModels
/-! # The formal composition coefficient of analytic data is analytic -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. For fixed `μ, j` the value `residualFormalComposition S c μ j x` is a fixed
polynomial with integer coefficients in finitely many inputs: the Taylor coefficients
`residualFormalTaylor S x α` with `|α| ≤ |μ|` and the values `c true ν i x` with `|ν| ≤ |μ|`,
`i ≤ j`. Make this explicit: expand `ringFastPolynomial`, `MvPolynomial.eval₂Hom`
(`MvPolynomial.eval₂_eq`), `MvPolynomial.coeff_mul`/`coeff_sum`, and `Polynomial.coeff_mul`,
`Polynomial.coeff_C_mul_X_pow`, to a finite sum of finite products of these inputs (a finite
`Finset.sum` of `Finset.prod`s). Then `Finset.analyticOnNhd_sum`, `AnalyticOnNhd.mul`,
`AnalyticOnNhd.pow` and analytic constants conclude. Alternatively prove by induction on the
`MvPolynomial`/`Polynomial` structure that every coefficient of an expression built by `+`, `*`
and `C` from analytic coefficient functions is analytic. -/

private theorem analyticOnNhd_formalSlowPolynomial_coeff_local
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (c : ℕ → E → ℂ) (hc : ∀ i, AnalyticOnNhd ℂ (c i) U) (j k : ℕ) :
    AnalyticOnNhd ℂ (fun x => (formalSlowPolynomial (fun i => c i x) j).coeff k) U := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ i ∈ Finset.range (j + 1), fun x => if k = i then c i x else 0) U := by
    apply Finset.analyticOnNhd_sum
    intro i hi
    by_cases hik : k = i
    · simpa [hik] using hc i
    · simpa [hik] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  simpa only [formalSlowPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    ← Finset.sum_fn] using hsum

private theorem coeff_ite_zero_local {p : Prop} [Decidable p]
    (P : Polynomial ℂ) (k : ℕ) :
    (if p then P else 0).coeff k = if p then P.coeff k else 0 := by
  by_cases hp : p <;> simp [hp]

private theorem analyticOnNhd_coeff_ringFastPolynomial_local
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (N : ℕ) (c : (Fin n → ℕ) → E → Polynomial ℂ)
    (hc : ∀ ν k, AnalyticOnNhd ℂ (fun x => (c ν x).coeff k) U)
    (m : Fin n →₀ ℕ) (k : ℕ) :
    AnalyticOnNhd ℂ
      (fun x => ((ringFastPolynomial N (fun ν => c ν x)).coeff m).coeff k) U := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ ν ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
          (fun ν => (∑ i, (ν i).val) ≤ N),
        fun x => if Finsupp.equivFunOnFinite.symm (fun i => (ν i).val) = m
          then (c (fun i => (ν i).val) x).coeff k else 0) U := by
    apply Finset.analyticOnNhd_sum
    intro ν hν
    by_cases h : Finsupp.equivFunOnFinite.symm (fun i => (ν i).val) = m
    · simpa [h] using hc (fun i => (ν i).val) k
    · simpa [h] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  simpa only [ringFastPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    Polynomial.finsetSum_coeff, coeff_ite_zero_local, ← Finset.sum_fn] using hsum

private theorem analyticOnNhd_polynomial_mul_coeff_local
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (P Q : E → Polynomial ℂ)
    (hP : ∀ k, AnalyticOnNhd ℂ (fun x => (P x).coeff k) U)
    (hQ : ∀ k, AnalyticOnNhd ℂ (fun x => (Q x).coeff k) U) (k : ℕ) :
    AnalyticOnNhd ℂ (fun x => (P x * Q x).coeff k) U := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ p ∈ Finset.antidiagonal k,
        fun x => (P x).coeff p.1 * (Q x).coeff p.2) U := by
    apply Finset.analyticOnNhd_sum
    intro p hp
    exact (hP p.1).mul (hQ p.2)
  simpa only [← Finset.sum_fn, Polynomial.coeff_mul] using hsum

private theorem analyticOnNhd_coeff_mul_ringFast_local
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (P Q : E → MvPolynomial (Fin n) (Polynomial ℂ))
    (hP : ∀ m k, AnalyticOnNhd ℂ (fun x => ((P x).coeff m).coeff k) U)
    (hQ : ∀ m k, AnalyticOnNhd ℂ (fun x => ((Q x).coeff m).coeff k) U)
    (m : Fin n →₀ ℕ) (k : ℕ) :
    AnalyticOnNhd ℂ (fun x => ((P x * Q x).coeff m).coeff k) U := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        fun x => ((P x).coeff p.1 * (Q x).coeff p.2).coeff k) U := by
    apply Finset.analyticOnNhd_sum
    intro p hp
    exact analyticOnNhd_polynomial_mul_coeff_local (fun x => (P x).coeff p.1)
      (fun x => (Q x).coeff p.2) (hP p.1) (hQ p.2) k
  simpa only [← Finset.sum_fn, MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff] using hsum

private theorem eval₂Hom_fastLast_monomial_poly_local {n : ℕ}
    (P : MvPolynomial (Fin n) (Polynomial ℂ))
    (g : Fin (n + 1) → MvPolynomial (Fin n) (Polynomial ℂ))
    (hg : ∀ i, g (Fin.castSucc i) = MvPolynomial.X i)
    (hlast : g (Fin.last n) = P) (ν : Fin (n + 1) →₀ ℕ) (c : Polynomial ℂ) :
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

private theorem analyticOnNhd_coeff_eval₂_ringFast_local
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (N : ℕ)
    (w : (Fin (n + 1) → ℕ) → E → Polynomial ℂ)
    (τ : (Fin n → ℕ) → E → Polynomial ℂ)
    (hw : ∀ ν k, AnalyticOnNhd ℂ (fun x => (w ν x).coeff k) U)
    (hτ : ∀ ν k, AnalyticOnNhd ℂ (fun x => (τ ν x).coeff k) U)
    (m : Fin n →₀ ℕ) (j : ℕ) :
    AnalyticOnNhd ℂ
      (fun x =>
        let P := ringFastPolynomial N (fun ν => τ ν x)
        let g := fun i : Fin (n + 1) =>
          if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
        ((MvPolynomial.eval₂Hom MvPolynomial.C g
          (ringFastPolynomial N (fun ν => w ν x))).coeff m).coeff j) U := by
  classical
  let P : E → MvPolynomial (Fin n) (Polynomial ℂ) := fun x =>
    ringFastPolynomial N (fun ν => τ ν x)
  have hP : ∀ k l, AnalyticOnNhd ℂ (fun x => ((P x).coeff k).coeff l) U := by
    intro k l
    exact analyticOnNhd_coeff_ringFastPolynomial_local N τ hτ k l
  have hpow : ∀ r k l,
      AnalyticOnNhd ℂ (fun x => (((P x) ^ r).coeff k).coeff l) U := by
    intro r
    induction r with
    | zero =>
        intro k l
        simpa using (analyticOnNhd_const :
          AnalyticOnNhd ℂ
            (fun _ : E => (((1 : MvPolynomial (Fin n) (Polynomial ℂ)).coeff k).coeff l)) U)
    | succ r ih =>
        intro k l
        simpa only [pow_succ] using
          (analyticOnNhd_coeff_mul_ringFast_local (fun x => (P x) ^ r) P ih hP k l)
  let g : E → Fin (n + 1) → MvPolynomial (Fin n) (Polynomial ℂ) := fun x i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P x
  have hg (x : E) (i : Fin n) : g x (Fin.castSucc i) = MvPolynomial.X i := by
    simp [g]
  have hlast (x : E) : g x (Fin.last n) = P x := by
    simp [g]
  have hterm (ν : Fin (n + 1) → ℕ) : AnalyticOnNhd ℂ
      (fun x =>
        ((MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) (w ν x))).coeff m).coeff j) U := by
    let fast := Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))
    have hmono : ∀ k l, AnalyticOnNhd ℂ
        (fun x => ((MvPolynomial.monomial fast (w ν x)).coeff k).coeff l) U := by
      intro k l
      by_cases hk : fast = k
      · simpa [hk, MvPolynomial.coeff_monomial] using hw ν l
      · simpa [hk, MvPolynomial.coeff_monomial] using
          (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
    have heval : ∀ x,
        MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) (w ν x)) =
        MvPolynomial.monomial fast (w ν x) * (P x) ^ ν (Fin.last n) := by
      intro x
      simpa [fast] using
        (eval₂Hom_fastLast_monomial_poly_local (P x) (g x) (hg x) (hlast x)
          (Finsupp.equivFunOnFinite.symm ν) (w ν x))
    have hmul := analyticOnNhd_coeff_mul_ringFast_local
      (fun x => MvPolynomial.monomial fast (w ν x))
      (fun x => (P x) ^ ν (Fin.last n)) hmono (hpow _ ) m j
    simpa only [← heval] using hmul
  let s : Finset (Fin (n + 1) → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
      (fun ν => (∑ i, (ν i).val) ≤ N)
  have hsum : AnalyticOnNhd ℂ
      (fun x =>
        ((MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (ringFastPolynomial N (fun ν => w ν x))).coeff m).coeff j) U := by
    change AnalyticOnNhd ℂ
      (fun x =>
        ((MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (∑ ν ∈ s, MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm (fun i => (ν i).val))
            (w (fun i => (ν i).val) x))).coeff m).coeff j) U
    simp only [map_sum, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff,
      ← Finset.sum_fn]
    apply Finset.analyticOnNhd_sum
    intro ν hν
    exact hterm (fun i => (ν i).val)
  simpa only [P, g] using hsum

/-- The `h^j` coefficient of the formal composed field is analytic wherever the field's Taylor
coefficients and the formal transformation coefficients are. Source: `06-additive.tex:475–493`. -/
theorem analyticOnNhd_residualFormalComposition (S : AdditiveBSpec)
    {U : Set (AdditiveBSlowArguments S)} (c : AdditiveBFormalArray S) (μ : AdditiveFastIndex S)
    (j : ℕ) (htaylor : ∀ α, AnalyticOnNhd ℂ (fun x => residualFormalTaylor S x α) U)
    (hc : ∀ ν i, AnalyticOnNhd ℂ (c true ν i) U) :
    AnalyticOnNhd ℂ (residualFormalComposition S c μ j) U := by
  classical
  let n := S.left.count + S.right.count
  let N := additiveFastDegree μ
  let w : (Fin (n + 1) → ℕ) → AdditiveBSlowArguments S → Polynomial ℂ :=
    fun α x => Polynomial.C (residualFormalTaylor S x α)
  let τ : (Fin n → ℕ) → AdditiveBSlowArguments S → Polynomial ℂ :=
    fun ν x => formalSlowPolynomial (fun i => c true ν i x) j
  have hw : ∀ α k, AnalyticOnNhd ℂ (fun x => (w α x).coeff k) U := by
    intro α k
    by_cases hk : k = 0
    · subst k
      simpa [w] using htaylor α
    · simpa [w, Polynomial.coeff_C, hk] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ
          (fun _ : AdditiveBSlowArguments S => (0 : ℂ)) U)
  have hτ : ∀ ν k, AnalyticOnNhd ℂ (fun x => (τ ν x).coeff k) U := by
    intro ν k
    exact analyticOnNhd_formalSlowPolynomial_coeff_local
      (fun i x => c true ν i x) (fun i => hc ν i) j k
  have h := analyticOnNhd_coeff_eval₂_ringFast_local N w τ hw hτ
    (Finsupp.equivFunOnFinite.symm μ) j
  change AnalyticOnNhd ℂ
    (fun x =>
      (ringCompositionCoefficient
        (fun α => Polynomial.C (residualFormalTaylor S x α))
        (fun ν => formalSlowPolynomial (fun i => c true ν i x) j) μ).coeff j) U
  simpa [ringCompositionCoefficient, w, τ, N] using h

end Hilbert16.AdditiveB
