import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# The coefficients of a reciprocal
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch (formal). Fix `μ`, `N := additiveFastDegree μ`, `a₀ := a 0`, `P := finiteFastPolynomial N a`, `E := P - C a₀`
(no constant term). For `f = z⁻¹`, `iteratedDeriv j f a₀ / j! = (-1)^j a₀^{-(j+1)}` (`iteratedDeriv` of `inv`, e.g. via
`iteratedDeriv_inv` / `iter_deriv_inv`, or induction with `deriv_zpow`). So the coefficients of `b := mixedCoefficientAnalytic
(fun z => z⁻¹) a` of degree `≤ N` are those of `S_N := ∑_{j ≤ N} (-1)^j a₀^{-(j+1)} E^j` (for an index `ν` of degree `K ≤ N` the
truncations at `K` and at `N` give the same coefficient, since `E^j` has no monomials of degree `< j` and `finiteFastPolynomial`
truncations agree below `K`). Telescoping, `(C a₀ + E) * S_N = 1 - (-1)^{N+1} a₀^{-(N+1)} E^{N+1}`, and `E^{N+1}` has only monomials
of degree `≥ N + 1`, so the coefficient at `μ` of `P * finiteFastPolynomial N b` is `if μ = 0 then 1 else 0` (truncating either
factor above degree `N` does not change a coefficient of degree `N`). -/
/-- Total degree is additive on exponent vectors. -/
private lemma recip_degree_add {n : ℕ} (d e : Fin n →₀ ℕ) :
    additiveFastDegree ⇑(d + e) = additiveFastDegree ⇑d + additiveFastDegree ⇑e := by
  simp [additiveFastDegree, Finset.sum_add_distrib]

private lemma recip_degree_le_of_add_eq {n : ℕ} {d e f : Fin n →₀ ℕ} (h : d + e = f) :
    additiveFastDegree ⇑d ≤ additiveFastDegree ⇑f ∧
      additiveFastDegree ⇑e ≤ additiveFastDegree ⇑f := by
  have h' := recip_degree_add d e
  rw [h] at h'
  omega

private lemma recip_degree_eq_zero {n : ℕ} {d : Fin n →₀ ℕ}
    (h : additiveFastDegree ⇑d = 0) : d = 0 := by
  unfold additiveFastDegree at h
  rw [Finset.sum_eq_zero_iff] at h
  ext i
  simpa using h i (Finset.mem_univ i)

/-- Coefficients of a difference of polynomials. -/
private lemma recip_coeff_sub {n : ℕ} (p q : MvPolynomial (Fin n) ℂ) (d : Fin n →₀ ℕ) :
    (p - q).coeff d = p.coeff d - q.coeff d := rfl

/-- Coefficients of the truncated polynomial of total degree at most `K`. -/
private lemma recip_coeff_finiteFastPolynomial {n : ℕ} {K : ℕ} (c : (Fin n → ℕ) → ℂ)
    (d : Fin n →₀ ℕ) (hd : additiveFastDegree ⇑d ≤ K) :
    (finiteFastPolynomial K c).coeff d = c ⇑d := by
  classical
  have hle : ∀ i, ⇑d i ≤ K := fun i =>
    le_trans (Finset.single_le_sum (f := fun j => ⇑d j) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ i)) hd
  unfold finiteFastPolynomial
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single (fun i => (⟨⇑d i, Nat.lt_succ_of_le (hle i)⟩ : Fin (K + 1)))]
  · simp
  · intro b _ hb
    rw [MvPolynomial.coeff_monomial]
    refine if_neg ?_
    intro hsame
    apply hb
    have hfun : (fun i => ((b i : Fin (K + 1)) : ℕ)) = ⇑d := by
      have h2 := congrArg (fun e : Fin n →₀ ℕ => ⇑e) hsame
      simpa using h2
    funext i
    exact Fin.ext (congrFun hfun i)
  · intro hmem
    exact (hmem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩)).elim

/-- Coefficients of a product, up to total degree `K`, depend only on the factors up to degree `K`. -/
private lemma recip_coeff_mul_congr {n : ℕ} {K : ℕ} {p p' q q' : MvPolynomial (Fin n) ℂ}
    (hp : ∀ d : Fin n →₀ ℕ, additiveFastDegree ⇑d ≤ K → p.coeff d = p'.coeff d)
    (hq : ∀ d : Fin n →₀ ℕ, additiveFastDegree ⇑d ≤ K → q.coeff d = q'.coeff d)
    (d : Fin n →₀ ℕ) (hd : additiveFastDegree ⇑d ≤ K) :
    (p * q).coeff d = (p' * q').coeff d := by
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨h1, h2⟩ := recip_degree_le_of_add_eq (Finset.HasAntidiagonal.mem_antidiagonal.1 hx)
  rw [hp x.1 (h1.trans hd), hq x.2 (h2.trans hd)]

private lemma recip_coeff_pow_congr {n : ℕ} {K : ℕ} {p q : MvPolynomial (Fin n) ℂ}
    (hpq : ∀ d : Fin n →₀ ℕ, additiveFastDegree ⇑d ≤ K → p.coeff d = q.coeff d) (j : ℕ) :
    ∀ d : Fin n →₀ ℕ, additiveFastDegree ⇑d ≤ K → (p ^ j).coeff d = (q ^ j).coeff d := by
  induction j with
  | zero => intro d _; simp
  | succ j ih =>
    intro d hd
    rw [pow_succ, pow_succ]
    exact recip_coeff_mul_congr ih hpq d hd

private lemma recip_coeff_sum_congr {n : ℕ} {K : ℕ} (s : Finset ℕ)
    {f g : ℕ → MvPolynomial (Fin n) ℂ}
    (h : ∀ j ∈ s, ∀ d : Fin n →₀ ℕ, additiveFastDegree ⇑d ≤ K → (f j).coeff d = (g j).coeff d)
    (d : Fin n →₀ ℕ) (hd : additiveFastDegree ⇑d ≤ K) :
    (∑ j ∈ s, f j).coeff d = (∑ j ∈ s, g j).coeff d := by
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  exact Finset.sum_congr rfl fun j hj => h j hj d hd

/-- Telescoping identity for a truncated geometric series. -/
private lemma recip_telescope {R : Type*} [CommRing R] (a0 x : R) (c : ℕ → R)
    (h0 : a0 * c 0 = 1) (hs : ∀ j, a0 * c (j + 1) = -c j) (M : ℕ) :
    (a0 + x) * ∑ j ∈ Finset.range (M + 1), c j * x ^ j = 1 + c M * x ^ (M + 1) := by
  induction M with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one, pow_one]
    linear_combination h0
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    linear_combination (x ^ (M + 1)) * hs M

/-- The polynomial `finiteFastPolynomial N a - C (a 0)` has no constant term. -/
private lemma recip_coeff_shifted_zero {n : ℕ} (a : (Fin n → ℕ) → ℂ) (N : ℕ) (d : Fin n →₀ ℕ)
    (hd : additiveFastDegree ⇑d = 0) :
    (finiteFastPolynomial N a - MvPolynomial.C (a 0)).coeff d = 0 := by
  obtain rfl := recip_degree_eq_zero hd
  rw [recip_coeff_sub,
    recip_coeff_finiteFastPolynomial (K := N) a 0 (by simp [additiveFastDegree]),
    MvPolynomial.coeff_C]
  simp

/-- A power of a polynomial without constant term has no monomials of degree below the exponent. -/
private lemma recip_coeff_pow_of_lt {n : ℕ} {p : MvPolynomial (Fin n) ℂ}
    (hp : ∀ d : Fin n →₀ ℕ, additiveFastDegree ⇑d = 0 → p.coeff d = 0) (j : ℕ) :
    ∀ d : Fin n →₀ ℕ, additiveFastDegree ⇑d < j → (p ^ j).coeff d = 0 := by
  induction j with
  | zero => intro d hd; exact absurd hd (Nat.not_lt_zero _)
  | succ j ih =>
    intro d hd
    rw [pow_succ, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum := recip_degree_add x.1 x.2
    rw [Finset.HasAntidiagonal.mem_antidiagonal.1 hx] at hsum
    by_cases h2 : additiveFastDegree ⇑x.2 = 0
    · rw [hp x.2 h2, mul_zero]
    · rw [ih x.1 (by omega), zero_mul]

/-- Raising the truncation level does not change coefficients of total degree at most `K`. -/
private lemma recip_truncation_congr {n : ℕ} (a : (Fin n → ℕ) → ℂ) (g : ℕ → ℂ) {K M : ℕ}
    (hKM : K ≤ M) (d : Fin n →₀ ℕ) (hd : additiveFastDegree ⇑d ≤ K) :
    (∑ j ∈ Finset.range (M + 1), MvPolynomial.C (g j) *
        (finiteFastPolynomial M a - MvPolynomial.C (a 0)) ^ j).coeff d =
      (∑ j ∈ Finset.range (K + 1), MvPolynomial.C (g j) *
        (finiteFastPolynomial K a - MvPolynomial.C (a 0)) ^ j).coeff d := by
  induction M, hKM using Nat.le_induction with
  | base => rfl
  | succ M hKM ih =>
    have hsplit : ∑ j ∈ Finset.range (M + 1 + 1), MvPolynomial.C (g j) *
        (finiteFastPolynomial (M + 1) a - MvPolynomial.C (a 0)) ^ j =
        ∑ j ∈ Finset.range (M + 1), MvPolynomial.C (g j) *
          (finiteFastPolynomial (M + 1) a - MvPolynomial.C (a 0)) ^ j +
        MvPolynomial.C (g (M + 1)) *
          (finiteFastPolynomial (M + 1) a - MvPolynomial.C (a 0)) ^ (M + 1) :=
      Finset.sum_range_succ _ _
    have hE : ∀ e : Fin n →₀ ℕ, additiveFastDegree ⇑e ≤ K →
        (finiteFastPolynomial (M + 1) a - MvPolynomial.C (a 0)).coeff e =
          (finiteFastPolynomial M a - MvPolynomial.C (a 0)).coeff e := by
      intro e he
      rw [recip_coeff_sub, recip_coeff_sub,
        recip_coeff_finiteFastPolynomial (K := M + 1) a e (by omega),
        recip_coeff_finiteFastPolynomial (K := M) a e (by omega)]
    have hA : ∀ e : Fin n →₀ ℕ, additiveFastDegree ⇑e ≤ K →
        (∑ j ∈ Finset.range (M + 1), MvPolynomial.C (g j) *
          (finiteFastPolynomial (M + 1) a - MvPolynomial.C (a 0)) ^ j).coeff e =
        (∑ j ∈ Finset.range (M + 1), MvPolynomial.C (g j) *
          (finiteFastPolynomial M a - MvPolynomial.C (a 0)) ^ j).coeff e :=
      recip_coeff_sum_congr _ (fun j _ e he =>
        recip_coeff_mul_congr (fun _ _ => rfl) (recip_coeff_pow_congr hE j) e he)
    have hB : ∀ e : Fin n →₀ ℕ, additiveFastDegree ⇑e ≤ K →
        (MvPolynomial.C (g (M + 1)) *
          (finiteFastPolynomial (M + 1) a - MvPolynomial.C (a 0)) ^ (M + 1)).coeff e = 0 := by
      intro e he
      rw [MvPolynomial.coeff_C_mul,
        recip_coeff_pow_of_lt (recip_coeff_shifted_zero a (M + 1)) (M + 1) e (by omega), mul_zero]
    rw [hsplit, MvPolynomial.coeff_add, hA d hd, hB d hd, add_zero]
    exact ih

/-- The Taylor coefficients of `z⁻¹` at a nonzero point. -/
private lemma recip_iteratedDeriv (x : ℂ) (hx : x ≠ 0) (j : ℕ) :
    iteratedDeriv j (fun z : ℂ => z⁻¹) x / (j.factorial : ℂ) = (-1) ^ j * (x ^ (j + 1))⁻¹ := by
  have hf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  have hexp : (-1 - (j : ℤ)) = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [iteratedDeriv_eq_iterate, iter_deriv_inv, hexp, zpow_neg, zpow_natCast]
  field_simp

/-- The coefficient product with the truncated analytic reciprocal, for any sequence `g`
with the Taylor coefficients of `z⁻¹`. -/
private lemma recip_core {n : ℕ} (a : (Fin n → ℕ) → ℂ) (ha0 : a 0 ≠ 0) (g : ℕ → ℂ)
    (hg : ∀ j, g j = (-1) ^ j * (a 0 ^ (j + 1))⁻¹) (μ : Fin n → ℕ) :
    mixedCoefficientProduct a (fun ν => (∑ j ∈ Finset.range (additiveFastDegree ν + 1),
        MvPolynomial.C (g j) *
          (finiteFastPolynomial (additiveFastDegree ν) a - MvPolynomial.C (a 0)) ^ j).coeff
          (Finsupp.equivFunOnFinite.symm ν)) μ = if μ = 0 then 1 else 0 := by
  have h0 : a 0 * g 0 = 1 := by
    simp [hg 0, ha0]
  have hs : ∀ j, a 0 * g (j + 1) = -g j := by
    intro j
    rw [hg (j + 1), hg j]
    field_simp
    ring
  have hc0 : (MvPolynomial.C (a 0) : MvPolynomial (Fin n) ℂ) * MvPolynomial.C (g 0) =
      (1 : MvPolynomial (Fin n) ℂ) := by
    rw [← map_mul, h0, map_one]
  have hcs : ∀ j : ℕ, (MvPolynomial.C (a 0) : MvPolynomial (Fin n) ℂ) *
      MvPolynomial.C (g (j + 1)) = -(MvPolynomial.C (g j) : MvPolynomial (Fin n) ℂ) := by
    intro j
    rw [← map_mul, hs j, map_neg]
  have htel := recip_telescope (MvPolynomial.C (a 0))
    (finiteFastPolynomial (additiveFastDegree μ) a - MvPolynomial.C (a 0))
    (fun j => MvPolynomial.C (g j)) hc0 hcs (additiveFastDegree μ)
  have hcancel : MvPolynomial.C (a 0) +
      (finiteFastPolynomial (additiveFastDegree μ) a - MvPolynomial.C (a 0)) =
      finiteFastPolynomial (additiveFastDegree μ) a := by ring
  rw [hcancel] at htel
  try dsimp only at htel
  unfold mixedCoefficientProduct
  have hF : ∀ d : Fin n →₀ ℕ, additiveFastDegree ⇑d ≤ additiveFastDegree μ →
      (finiteFastPolynomial (additiveFastDegree μ) (fun ν =>
        (∑ j ∈ Finset.range (additiveFastDegree ν + 1), MvPolynomial.C (g j) *
          (finiteFastPolynomial (additiveFastDegree ν) a - MvPolynomial.C (a 0)) ^ j).coeff
          (Finsupp.equivFunOnFinite.symm ν))).coeff d =
      (∑ j ∈ Finset.range (additiveFastDegree μ + 1), MvPolynomial.C (g j) *
        (finiteFastPolynomial (additiveFastDegree μ) a - MvPolynomial.C (a 0)) ^ j).coeff d := by
    intro d hd
    rw [recip_coeff_finiteFastPolynomial _ d hd]
    try dsimp only
    rw [Finsupp.equivFunOnFinite_symm_coe]
    exact (recip_truncation_congr a g hd d le_rfl).symm
  have hmu : additiveFastDegree ⇑(Finsupp.equivFunOnFinite.symm μ) ≤ additiveFastDegree μ := by
    rw [Finsupp.coe_equivFunOnFinite_symm]
  rw [recip_coeff_mul_congr (p := finiteFastPolynomial (additiveFastDegree μ) a)
    (p' := finiteFastPolynomial (additiveFastDegree μ) a) (fun _ _ => rfl) hF _ hmu]
  rw [htel, MvPolynomial.coeff_add, MvPolynomial.coeff_one, MvPolynomial.coeff_C_mul,
    recip_coeff_pow_of_lt (recip_coeff_shifted_zero a (additiveFastDegree μ))
      (additiveFastDegree μ + 1) (Finsupp.equivFunOnFinite.symm μ) (by omega),
    mul_zero, add_zero]
  by_cases hμ : μ = 0
  · subst hμ
    have hz : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by
      ext i
      simp
    simp [hz]
  · have hne : (0 : Fin n →₀ ℕ) ≠ Finsupp.equivFunOnFinite.symm μ := by
      intro h
      apply hμ
      have h2 := congrArg (fun e : Fin n →₀ ℕ => ⇑e) h
      simpa using h2.symm
    rw [if_neg hne, if_neg hμ]

/-- The array `mixedCoefficientAnalytic (z ↦ z⁻¹) a` is the coefficient array of the reciprocal of `a` when `a 0 ≠ 0`. -/
theorem mixedCoefficientProduct_inv {n : ℕ} (a : (Fin n → ℕ) → ℂ) (ha0 : a 0 ≠ 0) (μ : Fin n → ℕ) :
    mixedCoefficientProduct a (mixedCoefficientAnalytic (fun z => z⁻¹) a) μ = if μ = 0 then 1 else 0 := by
  exact recip_core a ha0 (fun j => iteratedDeriv j (fun z : ℂ => z⁻¹) (a 0) / (j.factorial : ℂ))
    (fun j => recip_iteratedDeriv (a 0) ha0 j) μ

end Hilbert16.MixedLayers
