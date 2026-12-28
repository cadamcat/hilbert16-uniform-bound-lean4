import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.AdditiveB.Pending.MajorantComposition
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBCompositionCoefficient
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBFieldTaylor
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveResidualCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.PrimitiveModels
/-! # The composition coefficients are bounded by the scaled composition majorant -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. (1) Congruence: put `t' ν := if ν < μ then t ν else 0`. The coefficient at `μ`
of the substituted polynomial only reads the coefficients of `T` at indices `ν ≤ μ`
(componentwise: a monomial of `F` times a product of monomials of `T` hits `μ` only if every
factor index is `≤ μ`), and `ν = μ` only through monomials of `F` with zero fast part, whose
coefficients vanish (`hfield` with `residualFieldMajorant = 0` there); so
`additiveBCompositionCoefficient … t μ x = additiveBCompositionCoefficient … t' μ x`
(`t' 0 = 0` by `ht0`; compare `Pending/CompositionCongr.lean`). (2) Majorants: for the field use
`F'_α := residualFieldMajorant S α * ∏ⱼ s ʲ ^ α (castAdd 1 j)` (`≥` the majorant since `s ≥ 1`),
for the transformation `T'_ν := β' ν * ∏ⱼ s j ^ ν j` with `β' ν := if ν < μ then β ν else 0`
(`≥ ‖t' ν x‖` by `ht`); `norm_coeff_eval₂_le_of_majorant` bounds the norm by the coefficient of
the substitution of these. (3) Scaling: both are the images of the unscaled
`realFastPolynomial`s under `X j ↦ C (s j) * X j` (an algebra hom fixing the last variable, which
commutes with the substitution), and the coefficient at `μ` of a polynomial so scaled is
`∏ⱼ s j ^ μ j` times its coefficient; this gives `(∏ s^μ) * residualCompositionMajorant S β' μ`. -/

private theorem eval₂_monomial_last {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (d : Fin (n + 1) →₀ ℕ) (r : R) :
    MvPolynomial.eval₂ MvPolynomial.C
        (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)
        (MvPolynomial.monomial d r) =
      MvPolynomial.C r *
        (MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm (fun i : Fin n => d (Fin.castAdd 1 i))) 1 *
          P ^ d (Fin.last n)) := by
  change MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)
    (MvPolynomial.monomial d r) = _
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_pow, Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.is_lt, ↓reduceDIte,
    dite_eq_right (lt_irrefl n)]
  change MvPolynomial.C r *
      ((∏ i : Fin n, MvPolynomial.X i ^ d (Fin.castAdd 1 i)) * P ^ d (Fin.last n)) = _
  rw [MvPolynomial.prod_X_pow (fun i : Fin n => d (Fin.castAdd 1 i)) Finset.univ]
  have hidx : Finsupp.indicator (Finset.univ : Finset (Fin n))
      (fun i _ => d (Fin.castAdd 1 i)) =
      Finsupp.equivFunOnFinite.symm (fun i : Fin n => d (Fin.castAdd 1 i)) := by
    ext i
    simp only [Finsupp.indicator_apply, Finset.mem_univ, dite_true,
      Finsupp.coe_equivFunOnFinite_symm]
  rw [hidx]

private theorem coeff_monomial_last_eval {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (d : Fin (n + 1) →₀ ℕ) (r : R) (m : Fin n →₀ ℕ) :
    (MvPolynomial.eval₂ MvPolynomial.C
        (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)
        (MvPolynomial.monomial d r)).coeff m =
      let k : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => d (Fin.castAdd 1 i))
      let j : ℕ := d (Fin.last n)
      if k ≤ m then r * (P ^ j).coeff (m - k) else 0 := by
  dsimp only
  rw [eval₂_monomial_last, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial_mul']
  split_ifs with hkm
  · simp
  · simp

private theorem eval₂_finiteFastPolynomial_coeff {n N : ℕ}
    (c : (Fin (n + 1) → ℕ) → ℂ) (P : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ) :
    (MvPolynomial.eval₂ MvPolynomial.C
        (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)
        (finiteFastPolynomial N c)).coeff m =
      ∑ μ ∈ (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
          (fun μ => (∑ i, (μ i).val) ≤ N),
        let k : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (μ (Fin.castAdd 1 i)).val)
        let j : ℕ := (μ (Fin.last n)).val
        if k ≤ m then c (fun i => (μ i).val) * (P ^ j).coeff (m - k) else 0 := by
  dsimp [finiteFastPolynomial]
  rw [MvPolynomial.eval₂_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  exact coeff_monomial_last_eval P (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val))
    (c (fun i => (μ i).val)) m

private theorem eval₂_realFastPolynomial_coeff {n N : ℕ}
    (c : (Fin (n + 1) → ℕ) → ℝ) (P : MvPolynomial (Fin n) ℝ) (m : Fin n →₀ ℕ) :
    (MvPolynomial.eval₂ MvPolynomial.C
        (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)
        (realFastPolynomial N c)).coeff m =
      ∑ μ ∈ (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
          (fun μ => (∑ i, (μ i).val) ≤ N),
        let k : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (μ (Fin.castAdd 1 i)).val)
        let j : ℕ := (μ (Fin.last n)).val
        if k ≤ m then c (fun i => (μ i).val) * (P ^ j).coeff (m - k) else 0 := by
  dsimp [realFastPolynomial]
  rw [MvPolynomial.eval₂_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  exact coeff_monomial_last_eval P (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val))
    (c (fun i => (μ i).val)) m

private theorem pow_coeff_congr_strict {n : ℕ}
    {P Q : MvPolynomial (Fin n) ℂ} {m : Fin n →₀ ℕ}
    (hcoeff : ∀ ν, ν ≤ m → ν ≠ m → P.coeff ν = Q.coeff ν) :
    ∀ j ν, ν ≤ m → ν ≠ m → (P ^ j).coeff ν = (Q ^ j).coeff ν := by
  intro j
  induction j with
  | zero =>
      intro ν hν hne
      simp
  | succ j ih =>
      intro ν hν hne
      rw [pow_succ, MvPolynomial.coeff_mul, pow_succ, MvPolynomial.coeff_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have hpq : p.1 + p.2 = ν := by
        exact Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hpν : p.1 ≤ ν := by rw [← hpq]; exact le_add_right le_rfl
      have hqν : p.2 ≤ ν := by rw [← hpq]; exact le_add_left le_rfl
      have hp_m : p.1 ≤ m := hpν.trans hν
      have hq_m : p.2 ≤ m := hqν.trans hν
      have hpne : p.1 ≠ m := by
        intro hpm
        apply hne
        apply le_antisymm hν
        calc
          m = p.1 := hpm.symm
          _ ≤ p.1 + p.2 := le_add_right le_rfl
          _ = ν := hpq
      have hqne : p.2 ≠ m := by
        intro hqm
        apply hne
        apply le_antisymm hν
        calc
          m = p.2 := hqm.symm
          _ ≤ p.1 + p.2 := le_add_left le_rfl
          _ = ν := hpq
      rw [ih p.1 hp_m hpne, hcoeff p.2 hq_m hqne]

private theorem finiteFastPolynomial_coeff_congr {n : ℕ} (N : ℕ)
    (c c' : (Fin n → ℕ) → ℂ) (a : Fin n →₀ ℕ)
    (h : c (fun i => a i) = c' (fun i => a i)) :
    (finiteFastPolynomial N c).coeff a = (finiteFastPolynomial N c').coeff a := by
  change (∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N),
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val))
      (c (fun i => (μ i).val))).coeff a =
    (∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N),
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val))
      (c' (fun i => (μ i).val))).coeff a
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro μ _
  rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs with he
  · have heq : (fun i => (μ i).val) = (fun i => a i) := by
      ext i
      have h2 := congrArg (fun f : Fin n →₀ ℕ => f i) he
      rw [Finsupp.coe_equivFunOnFinite_symm] at h2
      exact h2
    rw [heq, h]
  · rfl

private theorem coeff_nonneg_of_majorant {σ : Type*} {p : MvPolynomial σ ℂ} {q : MvPolynomial σ ℝ}
    (h : ∀ a, ‖p.coeff a‖ ≤ q.coeff a) (a : σ →₀ ℕ) : 0 ≤ q.coeff a :=
  (norm_nonneg _).trans (h a)

private theorem coeff_nonneg_mul {σ : Type*} [DecidableEq σ] {p r : MvPolynomial σ ℝ}
    (hp : ∀ a, 0 ≤ p.coeff a) (hr : ∀ a, 0 ≤ r.coeff a) (a : σ →₀ ℕ) :
    0 ≤ (p * r).coeff a := by
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hr _)

private theorem coeff_nonneg_pow {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ ℝ}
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

private theorem coeff_nonneg_prod {σ ι : Type*} (s : Finset ι) (p : ι → MvPolynomial σ ℝ)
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

private theorem norm_coeff_mul_le {σ : Type*} [DecidableEq σ] {p r : MvPolynomial σ ℂ}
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

private theorem norm_coeff_pow_le {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ ℂ}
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

private theorem norm_coeff_prod_le {σ ι : Type*} [DecidableEq σ] (s : Finset ι)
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

private theorem coeff_eval₂Hom_eq_sum {σ τ R : Type*} [CommSemiring R] (G : σ → MvPolynomial τ R)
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

private theorem norm_coeff_eval₂Hom_le {σ τ : Type*} [DecidableEq τ] (G : σ → MvPolynomial τ ℂ)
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

private theorem norm_coeff_eval₂_le_of_majorant' {n : ℕ} (F : MvPolynomial (Fin (n + 1)) ℂ)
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

private theorem norm_finiteFastPolynomial_coeff_le {n : ℕ} (N : ℕ)
    (c : (Fin n → ℕ) → ℂ) (C : (Fin n → ℕ) → ℝ)
    (h : ∀ ν, ‖c ν‖ ≤ C ν) (a : Fin n →₀ ℕ) :
    ‖(finiteFastPolynomial N c).coeff a‖ ≤ (realFastPolynomial N C).coeff a := by
  dsimp [finiteFastPolynomial, realFastPolynomial]
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs
  · exact h _
  · simp

private theorem realFastPolynomial_scaled_coeff {n : ℕ} (N : ℕ)
    (c : (Fin n → ℕ) → ℝ) (s : Fin n → ℝ) (a : Fin n →₀ ℕ) :
    (realFastPolynomial N (fun ν => c ν * ∏ i, s i ^ ν i)).coeff a =
      (realFastPolynomial N c).coeff a * ∏ i, s i ^ a i := by
  dsimp [realFastPolynomial]
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs with he
  · have heq : (fun i => (μ i).val) = (fun i => a i) := by
      ext i
      have h2 := congrArg (fun f : Fin n →₀ ℕ => f i) he
      rw [Finsupp.coe_equivFunOnFinite_symm] at h2
      exact h2
    congr 2
    ext i
    congr 1
    exact congrFun heq i
  · simp

private theorem one_le_pow_of_one_le' {x : ℝ} (hx : 1 ≤ x) (k : ℕ) : 1 ≤ x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    calc 1 = 1 * 1 := by ring
      _ ≤ x ^ k * x := mul_le_mul ih hx (by linarith) (by positivity)

private theorem one_le_prod_of_one_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    calc 1 = 1 * 1 := by ring
      _ ≤ f a * ∏ i ∈ s, f i := mul_le_mul hfa hs (by linarith) (by linarith [hfa])

private theorem pow_scaled_coeff {n : ℕ} {T T_scaled : MvPolynomial (Fin n) ℝ}
    (s : Fin n → ℝ) (hT : ∀ a, T_scaled.coeff a = T.coeff a * ∏ i, s i ^ a i) :
    ∀ (j : ℕ) (a : Fin n →₀ ℕ),
      (T_scaled ^ j).coeff a = (T ^ j).coeff a * ∏ i, s i ^ a i := by
  intro j
  induction j with
  | zero =>
      intro a
      simp only [pow_zero, MvPolynomial.coeff_one]
      split_ifs with ha
      · subst ha
        simp
      · simp
  | succ j ih =>
      intro a
      rw [pow_succ, MvPolynomial.coeff_mul, pow_succ, MvPolynomial.coeff_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpadd : p.1 + p.2 = a :=
        (Finset.HasAntidiagonal.mem_antidiagonal (n := a) (a := p)).mp hp
      rw [ih p.1, hT p.2]
      have hprod : (∏ i, s i ^ p.1 i) * (∏ i, s i ^ p.2 i) = ∏ i, s i ^ a i := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_add]
        congr 1
        have hpa : p.1 i + p.2 i = a i := by rw [← Finsupp.add_apply, hpadd]
        exact hpa
      calc (T ^ j).coeff p.1 * (∏ i, s i ^ p.1 i) * (T.coeff p.2 * ∏ i, s i ^ p.2 i)
          = (T ^ j).coeff p.1 * T.coeff p.2 * ((∏ i, s i ^ p.1 i) * (∏ i, s i ^ p.2 i)) := by ring
        _ = (T ^ j).coeff p.1 * T.coeff p.2 * (∏ i, s i ^ a i) := by rw [hprod]

open Classical in
/-- A composition coefficient is bounded by the composition majorant of the bounds of the
strictly smaller transformation coefficients, scaled by the monomial of the fast scales, when
the field's Taylor coefficients are bounded by the field majorant.
Source: `06-additive.tex:365–379`. -/
theorem norm_additiveBCompositionCoefficient_le (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (upper : Bool) (q R : ℝ) (t : AdditiveResidualCoefficients S) (μ : AdditiveFastIndex S)
    (x : AdditiveBPoint S) (s : Fin (S.left.count + S.right.count) → ℝ) (hs : ∀ j, 1 ≤ s j)
    (β : AdditiveFastIndex S → ℝ) (hβ : ∀ ν, 0 ≤ β ν)
    (hfield : ∀ α, ‖additiveBFieldTaylor G S upper q R x α‖ ≤ residualFieldMajorant S α)
    (ht0 : t 0 x = 0) (ht : ∀ ν, ν < μ → ‖t ν x‖ ≤ β ν * ∏ j, s j ^ ν j) :
    ‖additiveBCompositionCoefficient G S upper q R t μ x‖ ≤
      (∏ j, s j ^ μ j) * residualCompositionMajorant S (fun ν => if ν < μ then β ν else 0) μ := by
  have _ := hβ
  have _ := ht0
  let n := S.left.count + S.right.count
  let N := additiveFastDegree μ
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  let t' : AdditiveResidualCoefficients S := fun ν y => if ν < μ then t ν y else 0
  let β' : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then β ν else 0

  have hν_strict (ν : Fin n →₀ ℕ) (hνm : ν ≤ m) (hνne : ν ≠ m) : (fun i => ν i) < μ := by
    refine lt_iff_le_and_ne.mpr ⟨?_, ?_⟩
    · intro i
      have hi := hνm i
      have hmi : m i = μ i := by
        change (Finsupp.equivFunOnFinite.symm μ) i = μ i
        rw [Finsupp.coe_equivFunOnFinite_symm]
      rwa [hmi] at hi
    · intro heq
      apply hνne
      ext i
      have hi := congrFun heq i
      have hmi : m i = μ i := by
        change (Finsupp.equivFunOnFinite.symm μ) i = μ i
        rw [Finsupp.coe_equivFunOnFinite_symm]
      rwa [hmi]

  have ht_agree (ν : Fin n →₀ ℕ) (hνm : ν ≤ m) (hνne : ν ≠ m) :
      t (fun i => ν i) x = t' (fun i => ν i) x := by
    have hlt := hν_strict ν hνm hνne
    dsimp [t']
    split_ifs <;> rfl

  have hT_coeff (ν : Fin n →₀ ℕ) (hνm : ν ≤ m) (hνne : ν ≠ m) :
      (finiteFastPolynomial N (fun ν => t ν x)).coeff ν =
        (finiteFastPolynomial N (fun ν => t' ν x)).coeff ν :=
    finiteFastPolynomial_coeff_congr N (fun ν => t ν x) (fun ν => t' ν x) ν (ht_agree ν hνm hνne)

  have hfield_zero (d : Fin (n + 1) → Fin (N + 1))
      (hk0 : Finsupp.equivFunOnFinite.symm (fun i : Fin n => (d (Fin.castAdd 1 i)).val) = 0) :
      additiveBFieldTaylor G S upper q R x (fun i => (d i).val) = 0 := by
    have hpure : ∀ i : Fin n, (d (Fin.castAdd 1 i)).val = 0 := by
      intro i
      have h1 := congrArg (fun f : Fin n →₀ ℕ => f i) hk0
      rw [Finsupp.coe_equivFunOnFinite_symm, Finsupp.zero_apply] at h1
      exact h1
    have hmaj : residualFieldMajorant S (fun i => (d i).val) = 0 := by
      dsimp [residualFieldMajorant]
      split_ifs <;> rfl
    have hnorm := hfield (fun i => (d i).val)
    rw [hmaj] at hnorm
    exact norm_le_zero_iff.mp hnorm

  have h_congr : additiveBCompositionCoefficient G S upper q R t μ x =
      additiveBCompositionCoefficient G S upper q R t' μ x := by
    dsimp [additiveBCompositionCoefficient, n, N, m]
    rw [eval₂_finiteFastPolynomial_coeff, eval₂_finiteFastPolynomial_coeff]
    refine Finset.sum_congr rfl fun d hd => ?_
    dsimp
    split_ifs with hkm
    · by_cases hk0 : Finsupp.equivFunOnFinite.symm (fun i => (d (Fin.castAdd 1 i)).val) = 0
      · have hz := hfield_zero d hk0
        rw [hz, zero_mul, zero_mul]
      · have hne : m - Finsupp.equivFunOnFinite.symm (fun i => (d (Fin.castAdd 1 i)).val) ≠ m := by
          intro heq
          apply hk0
          ext i
          rw [Finsupp.zero_apply]
          have hi : (m - Finsupp.equivFunOnFinite.symm (fun i => (d (Fin.castAdd 1 i)).val)) i = m i :=
            congrArg (fun a : Fin n →₀ ℕ => a i) heq
          rw [Finsupp.tsub_apply] at hi
          have hki : (Finsupp.equivFunOnFinite.symm (fun i => (d (Fin.castAdd 1 i)).val)) i ≤ m i := hkm i
          omega
        have hpow := pow_coeff_congr_strict hT_coeff (d (Fin.last n)).val _ tsub_le_self hne
        rw [hpow]
    · rfl

  rw [h_congr]

  have hs_prod (α : Fin (n + 1) → ℕ) : 1 ≤ ∏ i : Fin n, s i ^ α (Fin.castAdd 1 i) :=
    one_le_prod_of_one_le Finset.univ _ (fun i _ => one_le_pow_of_one_le' (hs i) _)

  have hF_nonneg (α : Fin (n + 1) → ℕ) : 0 ≤ residualFieldMajorant S α :=
    (norm_nonneg _).trans (hfield α)

  have hF_le (α : Fin (n + 1) → ℕ) :
      ‖additiveBFieldTaylor G S upper q R x α‖ ≤
        residualFieldMajorant S α * ∏ i : Fin n, s i ^ α (Fin.castAdd 1 i) := by
    refine (hfield α).trans ?_
    calc residualFieldMajorant S α = residualFieldMajorant S α * 1 := by ring
      _ ≤ residualFieldMajorant S α * ∏ i : Fin n, s i ^ α (Fin.castAdd 1 i) :=
        mul_le_mul_of_nonneg_left (hs_prod α) (hF_nonneg α)

  let F_comp := finiteFastPolynomial N (additiveBFieldTaylor G S upper q R x)
  let F_real := realFastPolynomial N (fun α => residualFieldMajorant S α * ∏ i, s i ^ α (Fin.castAdd 1 i))
  let T_comp := finiteFastPolynomial N (fun ν => t' ν x)
  let T_real := realFastPolynomial N (fun ν => β' ν * ∏ i, s i ^ ν i)

  have hF_maj : ∀ a, ‖F_comp.coeff a‖ ≤ F_real.coeff a := fun a =>
    norm_finiteFastPolynomial_coeff_le N _ _ hF_le a

  have hT_maj : ∀ a, ‖T_comp.coeff a‖ ≤ T_real.coeff a := by
    intro a
    refine norm_finiteFastPolynomial_coeff_le N _ _ (fun ν => ?_) a
    dsimp [t', β']
    split_ifs with hν
    · exact ht ν hν
    · simp

  have h_majorant := norm_coeff_eval₂_le_of_majorant' F_comp F_real T_comp T_real hF_maj hT_maj m
  change ‖(MvPolynomial.eval₂ MvPolynomial.C
      (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T_comp) F_comp).coeff m‖ ≤ _ at h_majorant

  refine le_trans h_majorant ?_

  have hT_real_coeff : ∀ a, T_real.coeff a = (realFastPolynomial N β').coeff a * ∏ i, s i ^ a i :=
    realFastPolynomial_scaled_coeff N β' s

  have hT_pow : ∀ j a, (T_real ^ j).coeff a = ((realFastPolynomial N β') ^ j).coeff a * ∏ i, s i ^ a i :=
    pow_scaled_coeff s hT_real_coeff

  have hprod (k : Fin n →₀ ℕ) (hkm : k ≤ m) :
      (∏ i, s i ^ k i) * (∏ i, s i ^ (m - k) i) = ∏ i, s i ^ μ i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add]
    congr 1
    have hki : k i ≤ m i := hkm i
    have hm : k i + (m - k) i = m i := by
      rw [Finsupp.tsub_apply, Nat.add_sub_of_le hki]
    have hmi : m i = μ i := by
      change (Finsupp.equivFunOnFinite.symm μ) i = μ i
      rw [Finsupp.coe_equivFunOnFinite_symm]
    rw [hm, hmi]

  change (MvPolynomial.eval₂ MvPolynomial.C
      (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T_real) F_real).coeff m ≤ _
  rw [eval₂_realFastPolynomial_coeff]
  dsimp [residualCompositionMajorant, n, N, m]
  rw [eval₂_realFastPolynomial_coeff, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun d hd => ?_)
  dsimp
  split_ifs with hkm
  · have hk (i : Fin n) : (d (Fin.castAdd 1 i)).val =
        (Finsupp.equivFunOnFinite.symm (fun i => (d (Fin.castAdd 1 i)).val)) i :=
      (congrFun (Finsupp.coe_equivFunOnFinite_symm (fun i => (d (Fin.castAdd 1 i)).val)) i).symm
    have hprod_k : (∏ i : Fin n, s i ^ (d (Fin.castAdd 1 i)).val) =
        ∏ i : Fin n, s i ^ (Finsupp.equivFunOnFinite.symm (fun i => (d (Fin.castAdd 1 i)).val)) i :=
      Finset.prod_congr rfl (fun i _ => by rw [hk i])
    have hpow := hT_pow (d (Fin.last n)).val (m - Finsupp.equivFunOnFinite.symm (fun i => (d (Fin.castAdd 1 i)).val))
    rw [hprod_k, hpow]
    have hp := hprod (Finsupp.equivFunOnFinite.symm (fun i => (d (Fin.castAdd 1 i)).val)) hkm
    set k_val := Finsupp.equivFunOnFinite.symm (fun i => (d (Fin.castAdd 1 i)).val)
    set j_val := (d (Fin.last n)).val
    set c_val := residualFieldMajorant S (fun i => (d i).val)
    set P_coeff := ((realFastPolynomial N β') ^ j_val).coeff (m - k_val)
    change c_val * (∏ i, s i ^ k_val i) * (P_coeff * ∏ i, s i ^ (m - k_val) i) =
      (∏ i, s i ^ μ i) * (c_val * P_coeff)
    calc c_val * (∏ i, s i ^ k_val i) * (P_coeff * ∏ i, s i ^ (m - k_val) i)
        = ((∏ i, s i ^ k_val i) * ∏ i, s i ^ (m - k_val) i) * (c_val * P_coeff) := by ring
      _ = (∏ i, s i ^ μ i) * (c_val * P_coeff) := by rw [hp]
  · rw [mul_zero]

end Hilbert16.AdditiveB
