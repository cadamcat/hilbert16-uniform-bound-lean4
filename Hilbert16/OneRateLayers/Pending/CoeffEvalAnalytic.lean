import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.OneRateLayers.FormalBasics
/-!
# Analytic dependence of substituted finite polynomials
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open MvPolynomial Hilbert16.Blueprint.Elimination

/- Proof sketch. Call `P : E → MvPolynomial σ ℂ` coefficient-analytic if every
`fun x => (P x).coeff m` is analytic on `V`. Constants `C (f x)` with `f` analytic,
variables `X i`, sums and products are coefficient-analytic (`coeff_add`,
`coeff_mul`: finite sums of products; `coeff_C`, `coeff_X'`). Both finite fast
polynomials are finite sums of `monomial ν (w ν x) = C (w ν x) * ∏ X i ^ ν i`, and
`eval₂Hom C (lastSubst T)` of such a sum is a finite sum of
`C (w ν x) * ∏ (lastSubst T) i ^ ν i`. -/
/-- Every coefficient of a finite polynomial with analytic coefficients, after
substituting a finite polynomial with analytic coefficients for its last
variable, is analytic. -/
private def CoeffAnalytic {σ E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (V : Set E) (P : E → MvPolynomial σ ℂ) : Prop :=
  ∀ m : σ →₀ ℕ, AnalyticOnNhd ℂ (fun x => (P x).coeff m) V

private theorem coeffAnalytic_monomial {σ E : Type*} [DecidableEq σ] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Set E} (d : σ →₀ ℕ) (c : E → ℂ) (hc : AnalyticOnNhd ℂ c V) :
    CoeffAnalytic V (fun x => monomial d (c x) : E → MvPolynomial σ ℂ) := by
  intro m
  by_cases h : d = m
  · have : (fun x => (monomial d (c x) : MvPolynomial σ ℂ).coeff m) = c := by
      ext x
      simp [coeff_monomial, h]
    rw [this]
    exact hc
  · have : (fun x => (monomial d (c x) : MvPolynomial σ ℂ).coeff m) = fun _ => 0 := by
      ext x
      simp [coeff_monomial, h]
    rw [this]
    exact analyticOnNhd_const

private theorem coeffAnalytic_C {σ E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Set E} (c : E → ℂ) (hc : AnalyticOnNhd ℂ c V) :
    CoeffAnalytic V (fun x => C (c x) : E → MvPolynomial σ ℂ) := by
  classical
  intro m
  by_cases h : 0 = m
  · have : (fun x => (C (c x) : MvPolynomial σ ℂ).coeff m) = c := by
      ext x
      simp [coeff_C, h]
    rw [this]
    exact hc
  · have : (fun x => (C (c x) : MvPolynomial σ ℂ).coeff m) = fun _ => 0 := by
      ext x
      simp [coeff_C, h]
    rw [this]
    exact analyticOnNhd_const

private theorem coeffAnalytic_X {σ E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Set E} (i : σ) :
    CoeffAnalytic V (fun _ : E => (X i : MvPolynomial σ ℂ)) := by
  classical
  exact coeffAnalytic_monomial (Finsupp.single i 1) (fun _ => 1) analyticOnNhd_const

private theorem coeffAnalytic_sum {σ E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Set E} (s : Finset ι) (P : ι → E → MvPolynomial σ ℂ)
    (hP : ∀ i ∈ s, CoeffAnalytic V (P i)) :
    CoeffAnalytic V (fun x => ∑ i ∈ s, P i x) := by
  intro m
  have h_eq : (fun x => (∑ i ∈ s, P i x).coeff m) = fun x => ∑ i ∈ s, (P i x).coeff m := by
    ext x
    exact coeff_sum s (fun i => P i x) m
  rw [h_eq]
  exact Finset.analyticOnNhd_fun_sum s (fun i hi => hP i hi m)

private theorem coeffAnalytic_mul {σ E : Type*} [DecidableEq σ] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Set E} (P Q : E → MvPolynomial σ ℂ)
    (hP : CoeffAnalytic V P) (hQ : CoeffAnalytic V Q) :
    CoeffAnalytic V (fun x => P x * Q x) := by
  intro m
  have h_eq : (fun x => (P x * Q x).coeff m) =
      fun x => ∑ p ∈ Finset.antidiagonal m, (P x).coeff p.1 * (Q x).coeff p.2 := by
    ext x
    exact coeff_mul (P x) (Q x) m
  rw [h_eq]
  exact Finset.analyticOnNhd_fun_sum (Finset.antidiagonal m)
    (fun p _ => (hP p.1).mul (hQ p.2))

private theorem coeffAnalytic_pow {σ E : Type*} [DecidableEq σ] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Set E} (P : E → MvPolynomial σ ℂ) (hP : CoeffAnalytic V P) (k : ℕ) :
    CoeffAnalytic V (fun x => P x ^ k) := by
  induction k with
  | zero =>
    have : (fun x => P x ^ 0 : E → MvPolynomial σ ℂ) = fun _ => 1 := by
      funext x; exact pow_zero (P x)
    rw [this]
    simpa only [map_one] using coeffAnalytic_C (fun _ : E => (1 : ℂ)) analyticOnNhd_const
  | succ k ih =>
    have : (fun x => P x ^ (k + 1) : E → MvPolynomial σ ℂ) = fun x => P x * P x ^ k := by
      funext x; exact pow_succ' (P x) k
    rw [this]
    exact coeffAnalytic_mul P (fun x => P x ^ k) hP ih

private theorem coeffAnalytic_prod {σ E ι : Type*} [DecidableEq σ] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Set E} (s : Finset ι) (P : ι → E → MvPolynomial σ ℂ)
    (hP : ∀ i ∈ s, CoeffAnalytic V (P i)) :
    CoeffAnalytic V (fun x => ∏ i ∈ s, P i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : (fun x => ∏ i ∈ (∅ : Finset ι), P i x : E → MvPolynomial σ ℂ) = fun _ => 1 := by
      funext x; exact Finset.prod_empty
    rw [this]
    simpa only [map_one] using coeffAnalytic_C (fun _ : E => (1 : ℂ)) analyticOnNhd_const
  | @insert a s ha ih =>
    have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
    have hs_sub : ∀ i ∈ s, CoeffAnalytic V (P i) := fun i hi => hP i (Finset.mem_insert_of_mem hi)
    have : (fun x => ∏ i ∈ insert a s, P i x : E → MvPolynomial σ ℂ) =
        fun x => P a x * ∏ i ∈ s, P i x := by
      funext x; exact Finset.prod_insert ha
    rw [this]
    exact coeffAnalytic_mul (P a) (fun x => ∏ i ∈ s, P i x) (hP a ha_mem) (ih hs_sub)

private theorem coeffAnalytic_lastSubst {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {V : Set E} (T : E → MvPolynomial (Fin (n + 1)) ℂ)
    (hT : CoeffAnalytic V T) (i : Fin (n + 1)) :
    CoeffAnalytic V (fun x => lastSubst (T x) i) := by
  classical
  dsimp [lastSubst]
  split_ifs
  · exact coeffAnalytic_X _
  · exact hT

private theorem coeffAnalytic_eval₂Hom_monomial {σ E : Type*} [DecidableEq σ] [NormedAddCommGroup E]
    [NormedSpace ℂ E] {V : Set E} (d : σ →₀ ℕ) (c : E → ℂ) (hc : AnalyticOnNhd ℂ c V)
    (g : σ → E → MvPolynomial σ ℂ) (hg : ∀ i, CoeffAnalytic V (g i)) :
    CoeffAnalytic V (fun x => eval₂Hom C (fun i => g i x) (monomial d (c x))) := by
  have h_eq : (fun x => eval₂Hom C (fun i => g i x) (monomial d (c x))) =
      fun x => C (c x) * ∏ i ∈ d.support, (g i x) ^ (d i) := by
    funext x
    rw [eval₂Hom_monomial]
    rfl
  rw [h_eq]
  refine coeffAnalytic_mul _ _ (coeffAnalytic_C c hc) ?_
  refine coeffAnalytic_prod d.support _ ?_
  intro i _
  exact coeffAnalytic_pow (g i) (hg i) (d i)

private theorem coeffAnalytic_finiteFastPolynomial {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {V : Set E} (N : ℕ) (w : (Fin n → ℕ) → E → ℂ)
    (hw : ∀ ν, AnalyticOnNhd ℂ (w ν) V) :
    CoeffAnalytic V (fun x => finiteFastPolynomial N (fun ν => w ν x)) := by
  classical
  dsimp [finiteFastPolynomial]
  apply coeffAnalytic_sum
  intro μ _
  exact coeffAnalytic_monomial _ (fun x => w (fun i => (μ i).val) x) (hw _)

private theorem eval₂Hom_finiteFastPolynomial {n : ℕ} (N : ℕ) (w : (Fin n → ℕ) → ℂ)
    (σ : Fin n → MvPolynomial (Fin n) ℂ) :
    eval₂Hom C σ (finiteFastPolynomial N w) =
      ∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
          (fun μ => (∑ i, (μ i).val) ≤ N),
        eval₂Hom C σ
          (monomial (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val))
            (w (fun i => (μ i).val))) := by
  unfold finiteFastPolynomial
  exact map_sum (eval₂Hom C σ) _ _

theorem analyticOnNhd_coeff_eval₂_lastSubst {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {V : Set E} (N N' : ℕ) (w τ : (Fin (n + 1) → ℕ) → E → ℂ)
    (hw : ∀ ν, AnalyticOnNhd ℂ (w ν) V) (hτ : ∀ ν, AnalyticOnNhd ℂ (τ ν) V)
    (m : Fin (n + 1) →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x => (eval₂Hom C (lastSubst (finiteFastPolynomial N' fun ν => τ ν x))
      (finiteFastPolynomial N fun ν => w ν x)).coeff m) V := by
  classical
  set T := fun x => finiteFastPolynomial N' (fun ν => τ ν x)
  have hT : CoeffAnalytic V T := coeffAnalytic_finiteFastPolynomial N' τ hτ
  have hg : ∀ i, CoeffAnalytic V (fun x => lastSubst (T x) i) :=
    fun i => coeffAnalytic_lastSubst T hT i
  have h_poly : CoeffAnalytic V (fun x => eval₂Hom C (lastSubst (T x))
      (finiteFastPolynomial N fun ν => w ν x)) := by
    have h_eq : (fun x => eval₂Hom C (lastSubst (T x))
        (finiteFastPolynomial N fun ν => w ν x)) =
        fun x => ∑ μ ∈ (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
            (fun μ => (∑ i, (μ i).val) ≤ N),
          eval₂Hom C (lastSubst (T x))
            (monomial (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val))
              (w (fun i => (μ i).val) x)) := by
      funext x
      exact eval₂Hom_finiteFastPolynomial N (fun ν => w ν x) (lastSubst (T x))
    rw [h_eq]
    apply coeffAnalytic_sum
    intro μ _
    exact coeffAnalytic_eval₂Hom_monomial _ (fun x => w (fun i => (μ i).val) x)
      (hw _) (fun i x => lastSubst (T x) i) hg
  exact h_poly m

end Hilbert16.OneRateLayers
