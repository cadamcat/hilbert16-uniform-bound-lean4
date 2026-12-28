import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Basic
/-! # Coefficientwise majorants under substitution of the last variable -/

noncomputable section

namespace Hilbert16.AdditiveB

open scoped BigOperators

/- Proof sketch. Say `P ≼ P'` when `‖P.coeff a‖ ≤ P'.coeff a` for all `a` (then `P'` has
nonnegative coefficients). (1) `≼` is preserved by `+` (`coeff_add`, `norm_add_le`) and by `*`
(`MvPolynomial.coeff_mul`: a sum over `Finset.antidiagonal a`; `norm_sum_le`, `norm_mul`,
`mul_le_mul` with nonnegativity), hence by powers and finite sums; `X i ≼ X i`; `C c ≼ C c'` when
`‖c‖ ≤ c'`. (2) Write `F = Σ_{a ∈ F.support} monomial a (F.coeff a)`
(`MvPolynomial.as_sum`); the substitution is a ring hom, so it sends `monomial a c` to
`C c * ∏ᵢ (gᵢ) ^ aᵢ` with `gᵢ = X i` or `T` (`eval₂Hom_monomial`, `Finsupp.prod`). Hence the
substituted `F` is `≼` the sum over `F.support` of the substituted terms of `F'`, which is
coefficientwise at most the substitution of `F'` itself: the terms of `F'` outside `F.support`
are substituted products of polynomials with nonnegative coefficients (by (1), `T'` has
nonnegative coefficients from `hT`, `F'` from `hF`). -/

section Majorant

variable {σ τ : Type*}

/-- A real polynomial whose coefficients dominate the norms of a complex polynomial's
coefficients has nonnegative coefficients. -/
private theorem coeff_nonneg_of_majorant {p : MvPolynomial σ ℂ} {q : MvPolynomial σ ℝ}
    (h : ∀ a, ‖p.coeff a‖ ≤ q.coeff a) (a : σ →₀ ℕ) : 0 ≤ q.coeff a :=
  (norm_nonneg _).trans (h a)

/-- The product of two polynomials with nonnegative coefficients has nonnegative
coefficients. -/
private theorem coeff_nonneg_mul [DecidableEq σ] {p r : MvPolynomial σ ℝ}
    (hp : ∀ a, 0 ≤ p.coeff a) (hr : ∀ a, 0 ≤ r.coeff a) (a : σ →₀ ℕ) :
    0 ≤ (p * r).coeff a := by
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hr _)

/-- A power of a polynomial with nonnegative coefficients has nonnegative coefficients. -/
private theorem coeff_nonneg_pow [DecidableEq σ] {p : MvPolynomial σ ℝ}
    (hp : ∀ a, 0 ≤ p.coeff a) : ∀ (k : ℕ) (a : σ →₀ ℕ), 0 ≤ (p ^ k).coeff a := by
  intro k
  induction k with
  | zero =>
    intro a
    simp only [pow_zero, MvPolynomial.coeff_one]
    split <;> simp
  | succ k ih =>
    intro a
    simp only [pow_succ]
    exact coeff_nonneg_mul ih hp a

/-- A finite product of polynomials with nonnegative coefficients has nonnegative
coefficients. -/
private theorem coeff_nonneg_prod {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial σ ℝ)
    (hp : ∀ i ∈ s, ∀ a, 0 ≤ (p i).coeff a) : ∀ a, 0 ≤ (∏ i ∈ s, p i).coeff a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a
    simp only [Finset.prod_empty, MvPolynomial.coeff_one]
    split <;> simp
  | insert i s hi ih =>
    intro a
    simp only [Finset.prod_insert hi]
    exact coeff_nonneg_mul (hp i (Finset.mem_insert_self i s))
      (ih fun j hj => hp j (Finset.mem_insert_of_mem hj)) a

/-- If two polynomials have coefficientwise majorants, so does their product. -/
private theorem norm_coeff_mul_le [DecidableEq σ] {p r : MvPolynomial σ ℂ}
    {p' r' : MvPolynomial σ ℝ} (hp : ∀ a, ‖p.coeff a‖ ≤ p'.coeff a)
    (hr : ∀ a, ‖r.coeff a‖ ≤ r'.coeff a) (a : σ →₀ ℕ) :
    ‖(p * r).coeff a‖ ≤ (p' * r').coeff a := by
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine (norm_sum_le (Finset.antidiagonal a) fun x => p.coeff x.1 * r.coeff x.2).trans ?_
  refine Finset.sum_le_sum fun x _ => ?_
  calc ‖p.coeff x.1 * r.coeff x.2‖ = ‖p.coeff x.1‖ * ‖r.coeff x.2‖ := norm_mul _ _
    _ ≤ p'.coeff x.1 * ‖r.coeff x.2‖ :=
        mul_le_mul_of_nonneg_right (hp _) (norm_nonneg _)
    _ ≤ p'.coeff x.1 * r'.coeff x.2 :=
        mul_le_mul_of_nonneg_left (hr _) (coeff_nonneg_of_majorant hp _)

/-- If a polynomial has a coefficientwise majorant, so do all its powers. -/
private theorem norm_coeff_pow_le [DecidableEq σ] {p : MvPolynomial σ ℂ}
    {p' : MvPolynomial σ ℝ} (hp : ∀ a, ‖p.coeff a‖ ≤ p'.coeff a) :
    ∀ (k : ℕ) (a : σ →₀ ℕ), ‖(p ^ k).coeff a‖ ≤ (p' ^ k).coeff a := by
  intro k
  induction k with
  | zero =>
    intro a
    simp only [pow_zero, MvPolynomial.coeff_one]
    split <;> simp
  | succ k ih =>
    intro a
    simp only [pow_succ]
    exact norm_coeff_mul_le ih hp a

/-- If finitely many polynomials have coefficientwise majorants, so does their product. -/
private theorem norm_coeff_prod_le {ι : Type*} [DecidableEq σ] (s : Finset ι)
    (p : ι → MvPolynomial σ ℂ) (p' : ι → MvPolynomial σ ℝ)
    (hp : ∀ i ∈ s, ∀ a, ‖(p i).coeff a‖ ≤ (p' i).coeff a) :
    ∀ a, ‖(∏ i ∈ s, p i).coeff a‖ ≤ (∏ i ∈ s, p' i).coeff a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a
    simp only [Finset.prod_empty, MvPolynomial.coeff_one]
    split <;> simp
  | insert i s hi ih =>
    intro a
    simp only [Finset.prod_insert hi]
    exact norm_coeff_mul_le (hp i (Finset.mem_insert_self i s))
      (ih fun j hj => hp j (Finset.mem_insert_of_mem hj)) a

/-- A coefficient of a substituted polynomial is the sum over the monomials of the polynomial:
each monomial `monomial u c` contributes `c` times a coefficient of `∏ i ∈ u.support, G i ^ u i`.
Source: `06-additive.tex:365–379`. -/
private theorem coeff_eval₂Hom_eq_sum {R : Type*} [CommSemiring R] (G : σ → MvPolynomial τ R)
    (f : MvPolynomial σ R) (b : τ →₀ ℕ) :
    (MvPolynomial.eval₂Hom MvPolynomial.C G f).coeff b =
      ∑ u ∈ f.support, f.coeff u * (∏ i ∈ u.support, G i ^ u i).coeff b := by
  have h : MvPolynomial.eval₂Hom MvPolynomial.C G f
      = ∑ u ∈ f.support,
          MvPolynomial.eval₂Hom MvPolynomial.C G (MvPolynomial.monomial u (f.coeff u)) := by
    conv_lhs => rw [MvPolynomial.as_sum f]
    exact map_sum _ _ _
  rw [h, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [MvPolynomial.eval₂Hom_monomial, MvPolynomial.coeff_C_mul, Finsupp.prod]

/-- Substituting, for each variable, a coefficientwise-smaller polynomial into a
coefficientwise-smaller polynomial yields a coefficientwise-smaller polynomial. -/
private theorem norm_coeff_eval₂Hom_le [DecidableEq τ] (G : σ → MvPolynomial τ ℂ)
    (G' : σ → MvPolynomial τ ℝ) (hG : ∀ i b, ‖(G i).coeff b‖ ≤ (G' i).coeff b)
    (f : MvPolynomial σ ℂ) (f' : MvPolynomial σ ℝ) (hf : ∀ u, ‖f.coeff u‖ ≤ f'.coeff u)
    (b : τ →₀ ℕ) :
    ‖(MvPolynomial.eval₂Hom MvPolynomial.C G f).coeff b‖ ≤
      (MvPolynomial.eval₂Hom MvPolynomial.C G' f').coeff b := by
  have hfnn : ∀ u, 0 ≤ f'.coeff u := fun u => coeff_nonneg_of_majorant hf u
  rw [coeff_eval₂Hom_eq_sum, coeff_eval₂Hom_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ u ∈ f.support, ‖f.coeff u * (∏ i ∈ u.support, G i ^ u i).coeff b‖
      = ∑ u ∈ f.support, ‖f.coeff u‖ * ‖(∏ i ∈ u.support, G i ^ u i).coeff b‖ :=
        Finset.sum_congr rfl fun u _ => norm_mul _ _
    _ ≤ ∑ u ∈ f.support, f'.coeff u * (∏ i ∈ u.support, G' i ^ u i).coeff b := by
        refine Finset.sum_le_sum fun u _ => ?_
        exact (mul_le_mul_of_nonneg_right (hf u) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (norm_coeff_prod_le u.support (fun i => G i ^ u i)
            (fun i => G' i ^ u i) (fun i _ => norm_coeff_pow_le (hG i) (u i)) b) (hfnn u))
    _ ≤ ∑ v ∈ f'.support, f'.coeff v * (∏ i ∈ v.support, G' i ^ v i).coeff b := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro u hu
          by_contra h'u
          have h1 : f.coeff u ≠ 0 := by
            simpa [MvPolynomial.mem_support_iff] using hu
          have h2 : f'.coeff u = 0 := by
            simpa [MvPolynomial.mem_support_iff] using h'u
          have h3 : 0 < f'.coeff u := (norm_pos_iff.2 h1).trans_le (hf u)
          rw [h2] at h3
          exact lt_irrefl 0 h3
        · intro v _ _
          exact mul_nonneg (hfnn v)
            (coeff_nonneg_prod v.support (fun i => G' i ^ v i)
              (fun i _ => coeff_nonneg_pow (fun b => coeff_nonneg_of_majorant (hG i) b) (v i)) b)

end Majorant

/-- Coefficientwise majorants of a polynomial and of the polynomial substituted for its last
variable give a coefficientwise majorant of the substitution.
Source: `06-additive.tex:365–379`. -/
theorem norm_coeff_eval₂_le_of_majorant {n : ℕ} (F : MvPolynomial (Fin (n + 1)) ℂ)
    (F' : MvPolynomial (Fin (n + 1)) ℝ) (T : MvPolynomial (Fin n) ℂ)
    (T' : MvPolynomial (Fin n) ℝ) (hF : ∀ a, ‖F.coeff a‖ ≤ F'.coeff a)
    (hT : ∀ a, ‖T.coeff a‖ ≤ T'.coeff a) (a : Fin n →₀ ℕ) :
    ‖((MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin (n + 1) =>
        if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T)) F).coeff a‖ ≤
      ((MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin (n + 1) =>
        if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T')) F').coeff a := by
  have hG : ∀ (i : Fin (n + 1)) (b : Fin n →₀ ℕ),
      ‖(if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T).coeff b‖ ≤
        (if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T').coeff b := by
    intro i b
    by_cases h : i.val < n
    · simp only [dite_eq_left h, MvPolynomial.coeff_X]
      split <;> simp
    · simp only [dite_eq_right h]
      exact hT b
  exact norm_coeff_eval₂Hom_le _ _ hG F F' hF a

end Hilbert16.AdditiveB
