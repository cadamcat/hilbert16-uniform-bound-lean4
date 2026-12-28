import Hilbert16.AdditiveB.ComparisonDefs
import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBCompositionCoefficient
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBFieldTaylor
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveResidualCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.PrimitiveModels
/-! # The linear majorant of a difference of two composition coefficients -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Write `N := additiveFastDegree μ`, `P := finiteFastPolynomial N (t · x)`,
`P' := finiteFastPolynomial N (t' · x)`, `f := additiveBFieldTaylor G S upper q R x` and expand
`F(X, P) - F(X, P') = Σ_{α,k} f_{α,k} X^α (P^k - P'^k)`, `P^k - P'^k = (P - P') Σ_{i<k} P^i P'^{k-1-i}`.
Take the coefficient at `μ`: every product of coefficients that contributes has index sum
`μ`; by `ht0`, `ht0'` no factor has index `0`, and by `hpure` with `hfield` the pure state
increments `α` (zero fast part) vanish, so every coefficient index `ν` that occurs satisfies
`ν < μ`. Bound each term by `‖f_{α,k}‖ δ_{ν₁} β_{ν₂} ⋯ ∏ s^{ν₁ + ν₂ + ⋯}
= (∏ s^μ) (‖f_{α,k}‖ ∏ s^{-α}) δ_{ν₁} β_{ν₂} ⋯ ≤ (∏ s^μ) F_{α,k} δ_{ν₁} β_{ν₂} ⋯`; the sum of the
right sides is the coefficient at `μ` of `(∂_v F)(X, B) Δ`, i.e. `residualCompositionLinear`
(nonnegative coefficients throughout). Same bookkeeping as the proved
`norm_additiveBCompositionCoefficient_le` (AdditiveB/Pending/ResidualCompositionBound.lean),
with the telescoping identity for `P^k - P'^k`. -/
open Classical in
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
    (P : MvPolynomial (Fin n) R) (d : Fin (n + 1) →₀ ℕ) (r : R)
    (m : Fin n →₀ ℕ) :
    (MvPolynomial.eval₂ MvPolynomial.C
        (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)
        (MvPolynomial.monomial d r)).coeff m =
      let k : Fin n →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm (fun i => d (Fin.castAdd 1 i))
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
        let k : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm
          (fun i => (μ (Fin.castAdd 1 i)).val)
        let j : ℕ := (μ (Fin.last n)).val
        if k ≤ m then c (fun i => (μ i).val) * (P ^ j).coeff (m - k) else 0 := by
  dsimp [finiteFastPolynomial]
  rw [MvPolynomial.eval₂_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  exact coeff_monomial_last_eval P
    (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)) (c (fun i => (μ i).val)) m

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
      have hpq : p.1 + p.2 = ν := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hpν : p.1 ≤ ν := by rw [← hpq]; exact le_add_right le_rfl
      have hqν : p.2 ≤ ν := by rw [← hpq]; exact le_add_left le_rfl
      have hp_m : p.1 ≤ m := hpν.trans hν
      have hq_m : p.2 ≤ m := hqν.trans hν
      have hpne : p.1 ≠ m := by
        intro hpm
        apply hne
        apply le_antisymm hν
        calc m = p.1 := hpm.symm
          _ ≤ p.1 + p.2 := le_add_right le_rfl
          _ = ν := hpq
      have hqne : p.2 ≠ m := by
        intro hqm
        apply hne
        apply le_antisymm hν
        calc m = p.2 := hqm.symm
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

private theorem coeff_nonneg_of_majorant {σ : Type*} {p : MvPolynomial σ ℂ}
    {q : MvPolynomial σ ℝ} (h : ∀ a, ‖p.coeff a‖ ≤ q.coeff a) (a : σ →₀ ℕ) :
    0 ≤ q.coeff a := (norm_nonneg _).trans (h a)

private theorem coeff_nonneg_mul {σ : Type*} [DecidableEq σ]
    {p r : MvPolynomial σ ℝ} (hp : ∀ a, 0 ≤ p.coeff a) (hr : ∀ a, 0 ≤ r.coeff a)
    (a : σ →₀ ℕ) : 0 ≤ (p * r).coeff a := by
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hr _)

private theorem coeff_nonneg_pow {σ : Type*} [DecidableEq σ]
    {p : MvPolynomial σ ℝ} (hp : ∀ a, 0 ≤ p.coeff a) :
    ∀ (k : ℕ) (a : σ →₀ ℕ), 0 ≤ (p ^ k).coeff a := by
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

private theorem coeff_nonneg_prod {σ ι : Type*} [DecidableEq σ]
    (s : Finset ι) (p : ι → MvPolynomial σ ℝ)
    (hp : ∀ i ∈ s, ∀ a, 0 ≤ (p i).coeff a) (a : σ →₀ ℕ) :
    0 ≤ (∏ i ∈ s, p i).coeff a := by
  classical
  revert a
  induction s using Finset.induction_on with
  | empty =>
      intro a
      simp only [Finset.prod_empty, MvPolynomial.coeff_one]
      split <;> simp
  | insert i s hi ih =>
      intro a
      simp only [Finset.prod_insert hi]
      exact coeff_nonneg_mul (hp i (Finset.mem_insert_self i s))
        (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj))) a

private theorem coeff_eval₂Hom_eq_sum {σ τ R : Type*} [CommSemiring R]
    (G : σ → MvPolynomial τ R) (f : MvPolynomial σ R) (b : τ →₀ ℕ) :
    (MvPolynomial.eval₂Hom MvPolynomial.C G f).coeff b =
      ∑ u ∈ f.support, f.coeff u * (∏ i ∈ u.support, G i ^ u i).coeff b := by
  have h : MvPolynomial.eval₂Hom MvPolynomial.C G f =
      ∑ u ∈ f.support,
        MvPolynomial.eval₂Hom MvPolynomial.C G (MvPolynomial.monomial u (f.coeff u)) := by
    conv_lhs => rw [MvPolynomial.as_sum f]
    exact map_sum _ _ _
  rw [h, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [MvPolynomial.eval₂Hom_monomial, MvPolynomial.coeff_C_mul, Finsupp.prod]

private theorem coeff_nonneg_eval₂Hom {σ τ : Type*} [DecidableEq τ]
    (G : σ → MvPolynomial τ ℝ) (f : MvPolynomial σ ℝ)
    (hG : ∀ i b, 0 ≤ (G i).coeff b) (hf : ∀ u, 0 ≤ f.coeff u)
    (b : τ →₀ ℕ) : 0 ≤ (MvPolynomial.eval₂Hom MvPolynomial.C G f).coeff b := by
  rw [coeff_eval₂Hom_eq_sum]
  apply Finset.sum_nonneg
  intro u hu
  apply mul_nonneg (hf u)
  exact coeff_nonneg_prod u.support (fun i => G i ^ u i)
    (fun i _ => coeff_nonneg_pow (hG i) (u i)) b

private theorem norm_coeff_mul_le {σ : Type*} [DecidableEq σ]
    {p r : MvPolynomial σ ℂ} {p' r' : MvPolynomial σ ℝ}
    (hp : ∀ a, ‖p.coeff a‖ ≤ p'.coeff a)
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

private theorem norm_coeff_pow_le {σ : Type*} [DecidableEq σ]
    {p : MvPolynomial σ ℂ} {p' : MvPolynomial σ ℝ}
    (hp : ∀ a, ‖p.coeff a‖ ≤ p'.coeff a) :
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

private theorem sub_pow_eq_sum {R : Type*} [CommRing R] (a b : R) (k : ℕ) :
    a ^ k - b ^ k = ∑ i ∈ Finset.range k, a ^ i * (a - b) * b ^ (k - 1 - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_succ]
      calc
        a ^ k * a - b ^ k * b = (a ^ k - b ^ k) * b + a ^ k * (a - b) := by ring
        _ = (∑ i ∈ Finset.range k, a ^ i * (a - b) * b ^ (k - 1 - i)) * b +
              a ^ k * (a - b) := by rw [ih]
        _ = (∑ i ∈ Finset.range k, a ^ i * (a - b) * b ^ (k - 1 - i) * b) +
              a ^ k * (a - b) := by rw [Finset.sum_mul]
        _ = (∑ i ∈ Finset.range k, a ^ i * (a - b) * b ^ (k - i)) +
              a ^ k * (a - b) := by
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            have hik : i < k := Finset.mem_range.mp hi
            have he : k - 1 - i + 1 = k - i := by omega
            calc
              a ^ i * (a - b) * b ^ (k - 1 - i) * b =
                  a ^ i * (a - b) * (b ^ (k - 1 - i) * b) := by ring
              _ = a ^ i * (a - b) * b ^ (k - 1 - i + 1) := by rw [← pow_succ]
              _ = a ^ i * (a - b) * b ^ (k - i) := by rw [he]
        _ = (∑ i ∈ Finset.range k, a ^ i * (a - b) * b ^ (k + 1 - 1 - i)) +
              a ^ k * (a - b) * b ^ (k + 1 - 1 - k) := by
            have hleft :
                (∑ i ∈ Finset.range k, a ^ i * (a - b) * b ^ (k - i)) =
                  ∑ i ∈ Finset.range k, a ^ i * (a - b) * b ^ (k + 1 - 1 - i) := by
              apply Finset.sum_congr rfl
              intro i hi
              have he : k - i = k + 1 - 1 - i := by omega
              rw [he]
            have hlast : a ^ k * (a - b) = a ^ k * (a - b) * b ^ (k + 1 - 1 - k) := by
              have he : k + 1 - 1 - k = 0 := by omega
              rw [he]
              simp
            rw [hleft]
            congr 1
        _ = ∑ i ∈ Finset.range (k + 1), a ^ i * (a - b) * b ^ (k + 1 - 1 - i) := by
            rw [Finset.sum_range_succ]

private theorem norm_coeff_substitution_difference_le {n : ℕ}
    (F : MvPolynomial (Fin (n + 1)) ℂ) (F' : MvPolynomial (Fin (n + 1)) ℝ)
    (T T' : MvPolynomial (Fin n) ℂ) (B D : MvPolynomial (Fin n) ℝ)
    (hF : ∀ a, ‖F.coeff a‖ ≤ F'.coeff a)
    (hT : ∀ a, ‖T.coeff a‖ ≤ B.coeff a)
    (hT' : ∀ a, ‖T'.coeff a‖ ≤ B.coeff a)
    (hD : ∀ a, ‖(T - T').coeff a‖ ≤ D.coeff a)
    (m : Fin n →₀ ℕ) :
    ‖((MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T) F) -
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T') F)).coeff m‖ ≤
      ((MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else B)
        (MvPolynomial.pderiv (Fin.last n) F')) * D).coeff m := by
  classical
  let φ : Fin (n + 1) → MvPolynomial (Fin n) ℂ := fun i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T
  let φ' : Fin (n + 1) → MvPolynomial (Fin n) ℂ := fun i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T'
  let ψ : Fin (n + 1) → MvPolynomial (Fin n) ℝ := fun i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else B
  let evalT : MvPolynomial (Fin (n + 1)) ℂ →+* MvPolynomial (Fin n) ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C φ
  let evalT' : MvPolynomial (Fin (n + 1)) ℂ →+* MvPolynomial (Fin n) ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C φ'
  let evalB : MvPolynomial (Fin (n + 1)) ℝ →+* MvPolynomial (Fin n) ℝ :=
    MvPolynomial.eval₂Hom MvPolynomial.C ψ
  have hBnn : ∀ a, 0 ≤ B.coeff a := coeff_nonneg_of_majorant hT
  have hDnn : ∀ a, 0 ≤ D.coeff a := coeff_nonneg_of_majorant hD
  have hψnn : ∀ i a, 0 ≤ (ψ i).coeff a := by
    intro i a
    by_cases hi : i.val < n
    · simp only [ψ, dif_pos hi, MvPolynomial.coeff_X]
      split <;> simp
    · simpa only [ψ, dif_neg hi] using hBnn a
  have hmon (d : Fin (n + 1) →₀ ℕ) (c : ℂ) (c' : ℝ)
      (hc : ‖c‖ ≤ c') (hc' : 0 ≤ c') :
      ‖(evalT (MvPolynomial.monomial d c) - evalT' (MvPolynomial.monomial d c)).coeff m‖ ≤
        (evalB (MvPolynomial.pderiv (Fin.last n) (MvPolynomial.monomial d c')) * D).coeff m := by
    let k : ℕ := d (Fin.last n)
    let a : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm
      (fun i : Fin n => d (Fin.castAdd 1 i))
    let Uc : MvPolynomial (Fin n) ℂ := MvPolynomial.monomial a 1
    let Ur : MvPolynomial (Fin n) ℝ := MvPolynomial.monomial a 1
    let common : MvPolynomial (Fin n) ℝ :=
      MvPolynomial.C c' * (Ur * (B ^ (k - 1) * D))
    let term (i : ℕ) : MvPolynomial (Fin n) ℂ :=
      MvPolynomial.C c * (Uc * (T ^ i * ((T - T') * T' ^ (k - 1 - i))))
    have hC : ∀ b : Fin n →₀ ℕ,
        ‖(MvPolynomial.C c).coeff b‖ ≤ (MvPolynomial.C c').coeff b := by
      intro b
      by_cases hb : 0 = b
      · subst b
        simp [hc]
      · simp [MvPolynomial.coeff_C, hb]
    have hU : ∀ b : Fin n →₀ ℕ, ‖Uc.coeff b‖ ≤ Ur.coeff b := by
      intro b
      rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      split_ifs <;> simp
    have hsum : evalT (MvPolynomial.monomial d c) - evalT' (MvPolynomial.monomial d c) =
        ∑ i ∈ Finset.range k, term i := by
      dsimp [evalT, evalT']
      rw [eval₂_monomial_last, eval₂_monomial_last]
      calc
        MvPolynomial.C c * (Uc * T ^ k) - MvPolynomial.C c * (Uc * T' ^ k) =
            MvPolynomial.C c * (Uc * (T ^ k - T' ^ k)) := by ring_nf
        _ = MvPolynomial.C c * (Uc *
              (∑ i ∈ Finset.range k, T ^ i * (T - T') * T' ^ (k - 1 - i))) := by
            rw [sub_pow_eq_sum]
        _ = ∑ i ∈ Finset.range k, term i := by
            rw [Finset.mul_sum, Finset.mul_sum]
            simp only [term, mul_assoc]
    have hterm (i : ℕ) (hi : i ∈ Finset.range k) :
        ‖(term i).coeff m‖ ≤ common.coeff m := by
      have hik : i < k := Finset.mem_range.mp hi
      have hpowT := norm_coeff_pow_le hT i
      have hpowT' := norm_coeff_pow_le hT' (k - 1 - i)
      have hDT' : ∀ b, ‖((T - T') * T' ^ (k - 1 - i)).coeff b‖ ≤
          (D * B ^ (k - 1 - i)).coeff b := fun b => norm_coeff_mul_le hD hpowT' b
      have hinner : ∀ b, ‖(T ^ i * ((T - T') * T' ^ (k - 1 - i))).coeff b‖ ≤
          (B ^ i * (D * B ^ (k - 1 - i))).coeff b := fun b =>
            norm_coeff_mul_le hpowT hDT' b
      have hCU : ∀ b, ‖(MvPolynomial.C c * Uc).coeff b‖ ≤
          (MvPolynomial.C c' * Ur).coeff b := fun b => norm_coeff_mul_le hC hU b
      have hprod := norm_coeff_mul_le hCU hinner m
      have hexp : i + (k - 1 - i) = k - 1 := by omega
      have hpow : B ^ i * B ^ (k - 1 - i) = B ^ (k - 1) := by
        rw [← pow_add, hexp]
      have hreal :
          (MvPolynomial.C c' * Ur) * (B ^ i * (D * B ^ (k - 1 - i))) = common := by
        dsimp [common]
        calc
          (MvPolynomial.C c' * Ur) * (B ^ i * (D * B ^ (k - 1 - i))) =
              MvPolynomial.C c' * (Ur * ((B ^ i * B ^ (k - 1 - i)) * D)) := by ring
          _ = MvPolynomial.C c' * (Ur * (B ^ (k - 1) * D)) := by rw [hpow]
      calc
        ‖(term i).coeff m‖ =
            ‖((MvPolynomial.C c * Uc) * (T ^ i * ((T - T') * T' ^ (k - 1 - i)))).coeff m‖ := by
              congr 2
              dsimp [term]
              ring_nf
        _ ≤ ((MvPolynomial.C c' * Ur) *
              (B ^ i * (D * B ^ (k - 1 - i)))).coeff m := hprod
        _ = common.coeff m := by rw [hreal]
    have hsumBound :
        ‖(∑ i ∈ Finset.range k, term i).coeff m‖ ≤ (k : ℝ) * common.coeff m := by
      rw [MvPolynomial.coeff_sum]
      calc
        ‖∑ i ∈ Finset.range k, (term i).coeff m‖ ≤
            ∑ i ∈ Finset.range k, ‖(term i).coeff m‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range k, common.coeff m :=
            Finset.sum_le_sum fun i hi => hterm i hi
        _ = (k : ℝ) * common.coeff m := by simp
    let dderiv : Fin (n + 1) →₀ ℕ := d - Finsupp.single (Fin.last n) (1 : ℕ)
    have hK : Finsupp.equivFunOnFinite.symm
          (fun i : Fin n => dderiv (Fin.castAdd 1 i)) = a := by
      ext i
      have hne : Fin.castAdd 1 i ≠ Fin.last n := by
        intro he
        have hval : (Fin.castAdd 1 i).val = (Fin.last n).val := congrArg Fin.val he
        simp at hval
        omega
      simp [dderiv, a, Finsupp.tsub_apply, Finsupp.single_apply, hne.symm]
    have hlast : dderiv (Fin.last n) = k - 1 := by
      simp [dderiv, k, Finsupp.tsub_apply, Finsupp.single_apply]
    have hderivEval :
        evalB (MvPolynomial.pderiv (Fin.last n) (MvPolynomial.monomial d c')) =
          MvPolynomial.C (c' * (k : ℝ)) * (Ur * B ^ (k - 1)) := by
      rw [MvPolynomial.pderiv_monomial]
      dsimp [evalB]
      rw [eval₂_monomial_last]
      rw [hK, hlast]
    have htarget :
        (evalB (MvPolynomial.pderiv (Fin.last n) (MvPolynomial.monomial d c')) * D) =
          MvPolynomial.C (k : ℝ) * common := by
      rw [hderivEval]
      dsimp [common]
      rw [map_mul]
      ring
    calc
      ‖(evalT (MvPolynomial.monomial d c) - evalT' (MvPolynomial.monomial d c)).coeff m‖ =
          ‖(∑ i ∈ Finset.range k, term i).coeff m‖ := by rw [hsum]
      _ ≤ (k : ℝ) * common.coeff m := hsumBound
      _ = (evalB (MvPolynomial.pderiv (Fin.last n) (MvPolynomial.monomial d c')) * D).coeff m := by
          rw [htarget]
          simp only [MvPolynomial.coeff_C_mul]
  have hsumT : evalT F =
      ∑ a ∈ F.support, evalT (MvPolynomial.monomial a (F.coeff a)) := by
    conv_lhs => rw [MvPolynomial.as_sum F]
    exact map_sum _ _ _
  have hsumT' : evalT' F =
      ∑ a ∈ F.support, evalT' (MvPolynomial.monomial a (F.coeff a)) := by
    conv_lhs => rw [MvPolynomial.as_sum F]
    exact map_sum _ _ _
  have hdiff : evalT F - evalT' F =
      ∑ a ∈ F.support,
        (evalT (MvPolynomial.monomial a (F.coeff a)) -
          evalT' (MvPolynomial.monomial a (F.coeff a))) := by
    rw [hsumT, hsumT', Finset.sum_sub_distrib]
  have hderivSum : MvPolynomial.pderiv (Fin.last n) F' =
      ∑ a ∈ F'.support,
        MvPolynomial.pderiv (Fin.last n) (MvPolynomial.monomial a (F'.coeff a)) := by
    conv_lhs => rw [MvPolynomial.as_sum F']
    exact map_sum _ _ _
  have hupperSum : (evalB (MvPolynomial.pderiv (Fin.last n) F') * D).coeff m =
      ∑ a ∈ F'.support,
        (evalB (MvPolynomial.pderiv (Fin.last n) (MvPolynomial.monomial a (F'.coeff a))) * D).coeff m := by
    rw [hderivSum, map_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
  have hsubset : F.support ⊆ F'.support := by
    intro a ha
    have h1 : F.coeff a ≠ 0 := by simpa [MvPolynomial.mem_support_iff] using ha
    by_contra hnot
    have h2 : F'.coeff a = 0 := by simpa [MvPolynomial.mem_support_iff] using hnot
    have h3 : 0 < F'.coeff a := (norm_pos_iff.mpr h1).trans_le (hF a)
    rw [h2] at h3
    exact (lt_irrefl 0) h3
  have hupperTermNonneg (a : Fin (n + 1) →₀ ℕ) :
      0 ≤ (evalB (MvPolynomial.pderiv (Fin.last n)
        (MvPolynomial.monomial a (F'.coeff a))) * D).coeff m := by
    have hc' : 0 ≤ F'.coeff a := coeff_nonneg_of_majorant hF a
    have hpd : ∀ b, 0 ≤ (MvPolynomial.pderiv (Fin.last n)
        (MvPolynomial.monomial a (F'.coeff a))).coeff b := by
      intro b
      rw [MvPolynomial.coeff_pderiv]
      simp only [MvPolynomial.coeff_monomial]
      split_ifs <;> positivity
    exact coeff_nonneg_mul
      (fun b => coeff_nonneg_eval₂Hom ψ _ hψnn hpd b) hDnn m
  rw [hdiff, MvPolynomial.coeff_sum]
  calc
    ‖∑ a ∈ F.support,
        (evalT (MvPolynomial.monomial a (F.coeff a)) -
          evalT' (MvPolynomial.monomial a (F.coeff a))).coeff m‖ ≤
        ∑ a ∈ F.support,
          ‖(evalT (MvPolynomial.monomial a (F.coeff a)) -
            evalT' (MvPolynomial.monomial a (F.coeff a))).coeff m‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ F.support,
          (evalB (MvPolynomial.pderiv (Fin.last n)
            (MvPolynomial.monomial a (F'.coeff a))) * D).coeff m := by
          refine Finset.sum_le_sum fun a ha => ?_
          exact hmon a (F.coeff a) (F'.coeff a) (hF a)
            (coeff_nonneg_of_majorant hF a)
    _ ≤ ∑ a ∈ F'.support,
          (evalB (MvPolynomial.pderiv (Fin.last n)
            (MvPolynomial.monomial a (F'.coeff a))) * D).coeff m := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsubset ?_
          intro a ha hna
          exact hupperTermNonneg a
    _ = (evalB (MvPolynomial.pderiv (Fin.last n) F') * D).coeff m := by
          rw [← hupperSum]

private theorem finiteFastPolynomial_coeff_le {n : ℕ} (N : ℕ)
    (c : (Fin n → ℕ) → ℂ) (d : (Fin n → ℕ) → ℝ)
    (h : ∀ ν, ‖c ν‖ ≤ d ν) (a : Fin n →₀ ℕ) :
    ‖(finiteFastPolynomial N c).coeff a‖ ≤ (realFastPolynomial N d).coeff a := by
  dsimp [finiteFastPolynomial, realFastPolynomial]
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs
  · exact h _
  · simp

private theorem finiteFastPolynomial_sub {n : ℕ} (N : ℕ)
    (c c' : (Fin n → ℕ) → ℂ) :
    finiteFastPolynomial N (fun ν => c ν - c' ν) =
      finiteFastPolynomial N c - finiteFastPolynomial N c' := by
  classical
  dsimp [finiteFastPolynomial]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  ext a
  simp [MvPolynomial.coeff_monomial]

private theorem finiteFastPolynomial_scaled_coeff {n : ℕ} (N : ℕ)
    (c : (Fin n → ℕ) → ℂ) (s : Fin n → ℂ) :
    ∀ a : Fin n →₀ ℕ,
      (finiteFastPolynomial N (fun ν => c ν * ∏ i, s i ^ ν i)).coeff a =
        (finiteFastPolynomial N c).coeff a * ∏ i, s i ^ a i := by
  intro a
  dsimp [finiteFastPolynomial]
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

private theorem realFastPolynomial_scaled_coeff {n : ℕ} (N : ℕ)
    (c : (Fin n → ℕ) → ℝ) (s : Fin n → ℝ) :
    ∀ a : Fin n →₀ ℕ,
      (realFastPolynomial N (fun ν => c ν * ∏ i, s i ^ ν i)).coeff a =
        (realFastPolynomial N c).coeff a * ∏ i, s i ^ a i := by
  intro a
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

private theorem pow_scaled_coeff {R : Type*} [CommRing R] {n : ℕ}
    {T T_scaled : MvPolynomial (Fin n) R}
    (s : Fin n → R) (hT : ∀ a, T_scaled.coeff a = T.coeff a * ∏ i, s i ^ a i) :
    ∀ k a, (T_scaled ^ k).coeff a = (T ^ k).coeff a * ∏ i, s i ^ a i := by
  intro k
  induction k with
  | zero =>
      intro a
      simp only [pow_zero, MvPolynomial.coeff_one]
      split_ifs with ha
      · subst ha
        simp
      · simp
  | succ k ih =>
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
      calc (T ^ k).coeff p.1 * (∏ i, s i ^ p.1 i) *
            (T.coeff p.2 * ∏ i, s i ^ p.2 i)
          = (T ^ k).coeff p.1 * T.coeff p.2 *
              ((∏ i, s i ^ p.1 i) * (∏ i, s i ^ p.2 i)) := by ring
        _ = (T ^ k).coeff p.1 * T.coeff p.2 * (∏ i, s i ^ a i) := by rw [hprod]

private theorem finiteFastComposition_scaled {n N : ℕ}
    (f : (Fin (n + 1) → ℕ) → ℂ) (t : (Fin n → ℕ) → ℂ)
    (s : Fin n → ℂ) (m : Fin n →₀ ℕ) :
    (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) =>
          if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩
          else finiteFastPolynomial N (fun ν => t ν * ∏ j, s j ^ ν j))
        (finiteFastPolynomial N (fun α => f α *
          ∏ j, s j ^ α (Fin.castAdd 1 j)))).coeff m =
      (∏ j, s j ^ m j) *
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i : Fin (n + 1) =>
            if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩
            else finiteFastPolynomial N t)
          (finiteFastPolynomial N f)).coeff m := by
  classical
  let T := finiteFastPolynomial N t
  let T_scaled := finiteFastPolynomial N (fun ν => t ν * ∏ j, s j ^ ν j)
  have hTcoeff : ∀ a, T_scaled.coeff a = T.coeff a * ∏ j, s j ^ a j := by
    intro a
    exact finiteFastPolynomial_scaled_coeff N t s a
  have hpow := pow_scaled_coeff s hTcoeff
  change (MvPolynomial.eval₂ MvPolynomial.C
      (fun i : Fin (n + 1) =>
        if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T_scaled)
      (finiteFastPolynomial N (fun α => f α *
        ∏ j, s j ^ α (Fin.castAdd 1 j)))).coeff m =
    (∏ j, s j ^ m j) *
      (MvPolynomial.eval₂ MvPolynomial.C
        (fun i : Fin (n + 1) =>
          if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T)
        (finiteFastPolynomial N f)).coeff m
  rw [eval₂_finiteFastPolynomial_coeff, eval₂_finiteFastPolynomial_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  dsimp
  split_ifs with hkm
  · let k : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm
      (fun i => (d (Fin.castAdd 1 i)).val)
    let j : ℕ := (d (Fin.last n)).val
    have hk (i : Fin n) : (d (Fin.castAdd 1 i)).val = k i := by
      exact (congrFun (Finsupp.coe_equivFunOnFinite_symm
        (fun i => (d (Fin.castAdd 1 i)).val)) i).symm
    have hfieldScale :
        (∏ i : Fin n, s i ^ (d (Fin.castAdd 1 i)).val) = ∏ i : Fin n, s i ^ k i := by
      exact Finset.prod_congr rfl fun i _ => by rw [hk i]
    have hpowT := hpow j (m - k)
    have hprod : (∏ i, s i ^ k i) * (∏ i, s i ^ (m - k) i) = ∏ i, s i ^ m i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_add]
      congr 1
      have hki : k i ≤ m i := hkm i
      have hm : k i + (m - k) i = m i := by
        rw [Finsupp.tsub_apply, Nat.add_sub_of_le hki]
      exact hm
    rw [hfieldScale, hpowT]
    calc
      (f (fun i => (d i).val) * (∏ i, s i ^ k i)) *
          ((T ^ j).coeff (m - k) * ∏ i, s i ^ (m - k) i) =
        (f (fun i => (d i).val) * (T ^ j).coeff (m - k)) *
          ((∏ i, s i ^ k i) * ∏ i, s i ^ (m - k) i) := by ring
      _ = (f (fun i => (d i).val) * (T ^ j).coeff (m - k)) *
            (∏ i, s i ^ m i) := by rw [hprod]
      _ = (∏ i, s i ^ m i) *
            (f (fun i => (d i).val) * (T ^ j).coeff (m - k)) := by ring
  · simp

private theorem real_fast_scale_cancel {n : ℕ} (s : Fin n → ℝ)
    (hs : ∀ j, 0 < s j) (ν : Fin n → ℕ) :
    (∏ j, (s j)⁻¹ ^ ν j) * (∏ j, s j ^ ν j) = 1 := by
  rw [← Finset.prod_mul_distrib]
  calc
    (∏ j, (s j)⁻¹ ^ ν j * s j ^ ν j) = ∏ _j : Fin n, (1 : ℝ) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt (hs j)), one_pow]
    _ = 1 := by simp

private theorem complex_fast_scale_cancel {n : ℕ} (s : Fin n → ℝ)
    (hs : ∀ j, 0 < s j) (ν : Fin n → ℕ) :
    (∏ j, ((s j : ℂ)⁻¹) ^ ν j) * (∏ j, (s j : ℂ) ^ ν j) = 1 := by
  rw [← Finset.prod_mul_distrib]
  calc
    (∏ j, ((s j : ℂ)⁻¹) ^ ν j * (s j : ℂ) ^ ν j) = ∏ _j : Fin n, (1 : ℂ) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [← mul_pow, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hs j))), one_pow]
    _ = 1 := by simp

private theorem norm_complex_fast_scale_inv {n : ℕ} (s : Fin n → ℝ)
    (hs : ∀ j, 0 < s j) (ν : Fin n → ℕ) :
    ‖∏ j, ((s j : ℂ)⁻¹) ^ ν j‖ = ∏ j, (s j)⁻¹ ^ ν j := by
  rw [norm_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs j)]

private theorem norm_complex_fast_scale {n : ℕ} (s : Fin n → ℝ)
    (hs : ∀ j, 0 < s j) (ν : Fin n → ℕ) :
    ‖∏ j, (s j : ℂ) ^ ν j‖ = ∏ j, s j ^ ν j := by
  rw [norm_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs j)]

open Classical in
/-- A difference of two composition coefficients is bounded by the linear composition
majorant of the coefficient differences, with fast scales `s` (the field's Taylor
coefficients, divided by the scales of their fast monomial, are bounded by `F`).
Source: `06-additive.tex:255–264,594–604`. -/
theorem norm_additiveBCompositionCoefficient_sub_le (G : AdditiveLateralGeometry)
    (S : AdditiveBSpec) (upper : Bool) (q R : ℝ) (t t' : AdditiveResidualCoefficients S)
    (μ : AdditiveFastIndex S) (x : AdditiveBPoint S)
    (s : Fin (S.left.count + S.right.count) → ℝ) (hs : ∀ j, 0 < s j)
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ) (hF : ∀ α, 0 ≤ F α)
    (hpure : ∀ α, (∀ j, α (Fin.castSucc j) = 0) → F α = 0)
    (hfield : ∀ α, ‖additiveBFieldTaylor G S upper q R x α‖ *
      ∏ j, (s j)⁻¹ ^ α (Fin.castSucc j) ≤ F α)
    (β δ : AdditiveFastIndex S → ℝ) (hβ : ∀ ν, 0 ≤ β ν) (hδ : ∀ ν, 0 ≤ δ ν)
    (ht0 : t 0 x = 0) (ht0' : t' 0 x = 0)
    (ht : ∀ ν, ν < μ → ‖t ν x‖ ≤ β ν * ∏ j, s j ^ ν j)
    (ht' : ∀ ν, ν < μ → ‖t' ν x‖ ≤ β ν * ∏ j, s j ^ ν j)
    (htt : ∀ ν, ν < μ → ‖t ν x - t' ν x‖ ≤ δ ν * ∏ j, s j ^ ν j) :
    ‖additiveBCompositionCoefficient G S upper q R t μ x -
        additiveBCompositionCoefficient G S upper q R t' μ x‖ ≤
      (∏ j, s j ^ μ j) * residualCompositionLinear S F (fun ν => if ν < μ then β ν else 0)
        (fun ν => if ν < μ then δ ν else 0) μ := by
  let n := S.left.count + S.right.count
  let N := additiveFastDegree μ
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  let fieldCoeff := additiveBFieldTaylor G S upper q R x
  let tLow : AdditiveResidualCoefficients S := fun ν y => if ν < μ then t ν y else 0
  let t'Low : AdditiveResidualCoefficients S := fun ν y => if ν < μ then t' ν y else 0
  let βLow : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then β ν else 0
  let δLow : AdditiveFastIndex S → ℝ := fun ν => if ν < μ then δ ν else 0

  have hν_strict (ν : Fin n →₀ ℕ) (hνm : ν ≤ m) (hνne : ν ≠ m) :
      (fun i => ν i) < μ := by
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
      t (fun i => ν i) x = tLow (fun i => ν i) x := by
    have hlt := hν_strict ν hνm hνne
    change t (fun i => ν i) x =
      (if (fun i => ν i) < μ then t (fun i => ν i) x else 0)
    rw [if_pos hlt]
  have ht'_agree (ν : Fin n →₀ ℕ) (hνm : ν ≤ m) (hνne : ν ≠ m) :
      t' (fun i => ν i) x = t'Low (fun i => ν i) x := by
    have hlt := hν_strict ν hνm hνne
    change t' (fun i => ν i) x =
      (if (fun i => ν i) < μ then t' (fun i => ν i) x else 0)
    rw [if_pos hlt]

  have ht_coeff (ν : Fin n →₀ ℕ) (hνm : ν ≤ m) (hνne : ν ≠ m) :
      (finiteFastPolynomial N (fun ν => t ν x)).coeff ν =
        (finiteFastPolynomial N (fun ν => tLow ν x)).coeff ν :=
    finiteFastPolynomial_coeff_congr N (fun ν => t ν x) (fun ν => tLow ν x) ν
      (ht_agree ν hνm hνne)
  have ht'_coeff (ν : Fin n →₀ ℕ) (hνm : ν ≤ m) (hνne : ν ≠ m) :
      (finiteFastPolynomial N (fun ν => t' ν x)).coeff ν =
        (finiteFastPolynomial N (fun ν => t'Low ν x)).coeff ν :=
    finiteFastPolynomial_coeff_congr N (fun ν => t' ν x) (fun ν => t'Low ν x) ν
      (ht'_agree ν hνm hνne)

  have hfield_zero (d : Fin (n + 1) → Fin (N + 1))
      (hk0 : Finsupp.equivFunOnFinite.symm
        (fun i : Fin n => (d (Fin.castAdd 1 i)).val) = 0) :
      fieldCoeff (fun i => (d i).val) = 0 := by
    have hpureCoord : ∀ i : Fin n, (d (Fin.castAdd 1 i)).val = 0 := by
      intro i
      have h := congrArg (fun a : Fin n →₀ ℕ => a i) hk0
      rw [Finsupp.coe_equivFunOnFinite_symm, Finsupp.zero_apply] at h
      exact h
    have hFzero : F (fun i => (d i).val) = 0 :=
      hpure (fun i => (d i).val) hpureCoord
    have hscalePos : 0 < ∏ j : Fin n,
        (s j)⁻¹ ^ (fun i => (d i).val) (Fin.castSucc j) := by
      apply Finset.prod_pos
      intro j hj
      exact pow_pos (inv_pos.mpr (hs j)) _
    have hmulzero : ‖fieldCoeff (fun i => (d i).val)‖ *
        ∏ j : Fin n, (s j)⁻¹ ^ (fun i => (d i).val) (Fin.castSucc j) = 0 := by
      have hle : ‖fieldCoeff (fun i => (d i).val)‖ *
          ∏ j : Fin n, (s j)⁻¹ ^ (fun i => (d i).val) (Fin.castSucc j) ≤
            F (fun i => (d i).val) := by
        change ‖additiveBFieldTaylor G S upper q R x (fun i => (d i).val)‖ *
          ∏ j : Fin n, (s j)⁻¹ ^ (fun i => (d i).val) (Fin.castSucc j) ≤
            F (fun i => (d i).val)
        exact hfield (fun i => (d i).val)
      apply le_antisymm
      · simpa [hFzero] using hle
      · exact mul_nonneg (norm_nonneg _) hscalePos.le
    have hnormzero : ‖fieldCoeff (fun i => (d i).val)‖ = 0 :=
      (mul_eq_zero.mp hmulzero).resolve_right (ne_of_gt hscalePos)
    exact norm_eq_zero.mp hnormzero

  have hcongr : additiveBCompositionCoefficient G S upper q R t μ x =
      additiveBCompositionCoefficient G S upper q R tLow μ x := by
    dsimp [additiveBCompositionCoefficient, n, N, m]
    rw [eval₂_finiteFastPolynomial_coeff, eval₂_finiteFastPolynomial_coeff]
    refine Finset.sum_congr rfl fun d hd => ?_
    dsimp
    split_ifs with hkm
    · let k : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm
        (fun i => (d (Fin.castAdd 1 i)).val)
      by_cases hk0 : k = 0
      · have hz := hfield_zero d hk0
        have hz' : additiveBFieldTaylor G S upper q R x (fun i => (d i).val) = 0 := by
          simpa [fieldCoeff] using hz
        rw [hz', zero_mul, zero_mul]
      · have hne : m - k ≠ m := by
          intro heq
          apply hk0
          ext i
          rw [Finsupp.zero_apply]
          have hi : (m - k) i = m i := congrArg (fun a : Fin n →₀ ℕ => a i) heq
          rw [Finsupp.tsub_apply] at hi
          have hki : k i ≤ m i := hkm i
          omega
        have hpow := pow_coeff_congr_strict ht_coeff (d (Fin.last n)).val
          (m - k) (tsub_le_self) hne
        rw [hpow]
    · rfl
  have hcongr' : additiveBCompositionCoefficient G S upper q R t' μ x =
      additiveBCompositionCoefficient G S upper q R t'Low μ x := by
    dsimp [additiveBCompositionCoefficient, n, N, m]
    rw [eval₂_finiteFastPolynomial_coeff, eval₂_finiteFastPolynomial_coeff]
    refine Finset.sum_congr rfl fun d hd => ?_
    dsimp
    split_ifs with hkm
    · let k : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm
        (fun i => (d (Fin.castAdd 1 i)).val)
      by_cases hk0 : k = 0
      · have hz := hfield_zero d hk0
        have hz' : additiveBFieldTaylor G S upper q R x (fun i => (d i).val) = 0 := by
          simpa [fieldCoeff] using hz
        rw [hz', zero_mul, zero_mul]
      · have hne : m - k ≠ m := by
          intro heq
          apply hk0
          ext i
          rw [Finsupp.zero_apply]
          have hi : (m - k) i = m i := congrArg (fun a : Fin n →₀ ℕ => a i) heq
          rw [Finsupp.tsub_apply] at hi
          have hki : k i ≤ m i := hkm i
          omega
        have hpow := pow_coeff_congr_strict ht'_coeff (d (Fin.last n)).val
          (m - k) (tsub_le_self) hne
        rw [hpow]
    · rfl

  let scaleC : Fin n → ℂ := fun j => (s j : ℂ)
  let invScaleC : AdditiveFastIndex S → ℂ := fun ν =>
    ∏ j, (scaleC j)⁻¹ ^ ν j
  let fieldNorm : (Fin (n + 1) → ℕ) → ℂ := fun α =>
    fieldCoeff α * invScaleC (fun j => α (Fin.castAdd 1 j))
  let tNorm : AdditiveResidualCoefficients S := fun ν y =>
    if ν < μ then t ν y * invScaleC ν else 0
  let t'Norm : AdditiveResidualCoefficients S := fun ν y =>
    if ν < μ then t' ν y * invScaleC ν else 0

  have hInvNorm (ν : AdditiveFastIndex S) :
      ‖invScaleC ν‖ = ∏ j, (s j)⁻¹ ^ ν j := by
    exact norm_complex_fast_scale_inv s hs ν
  have hInvCancel (ν : AdditiveFastIndex S) :
      invScaleC ν * ∏ j, scaleC j ^ ν j = 1 := by
    dsimp [invScaleC, scaleC]
    exact complex_fast_scale_cancel s hs ν
  have hInvRealPos (ν : AdditiveFastIndex S) :
      0 < ∏ j, (s j)⁻¹ ^ ν j := by
    apply Finset.prod_pos
    intro j hj
    exact pow_pos (inv_pos.mpr (hs j)) _
  have hScaleRealPos (ν : AdditiveFastIndex S) :
      0 < ∏ j, s j ^ ν j := by
    apply Finset.prod_pos
    intro j hj
    exact pow_pos (hs j) _

  have hfieldNormBound (α : Fin (n + 1) → ℕ) :
      ‖fieldNorm α‖ ≤ F α := by
    dsimp [fieldNorm]
    rw [norm_mul, hInvNorm]
    exact hfield α
  have htNormBound (ν : AdditiveFastIndex S) : ‖tNorm ν x‖ ≤ βLow ν := by
    by_cases hν : ν < μ
    · have htn := ht ν hν
      have hscale := hScaleRealPos ν
      have hinv := hInvRealPos ν
      have hcancel := real_fast_scale_cancel s hs ν
      have htEq : tNorm ν x = t ν x * invScaleC ν := by simp [tNorm, hν]
      have hβEq : βLow ν = β ν := by simp [βLow, hν]
      rw [htEq, hβEq, norm_mul, hInvNorm]
      calc
        ‖t ν x‖ * ∏ j, (s j)⁻¹ ^ ν j ≤
            (β ν * ∏ j, s j ^ ν j) * ∏ j, (s j)⁻¹ ^ ν j :=
              mul_le_mul_of_nonneg_right htn hinv.le
        _ = β ν := by
          calc
            (β ν * ∏ j, s j ^ ν j) * ∏ j, (s j)⁻¹ ^ ν j =
                β ν * ((∏ j, (s j)⁻¹ ^ ν j) * ∏ j, s j ^ ν j) := by ring
            _ = β ν := by rw [hcancel]; simp
    · simp [tNorm, βLow, hν]
  have ht'NormBound (ν : AdditiveFastIndex S) : ‖t'Norm ν x‖ ≤ βLow ν := by
    by_cases hν : ν < μ
    · have ht'n := ht' ν hν
      have hinv := hInvRealPos ν
      have hcancel := real_fast_scale_cancel s hs ν
      have htEq : t'Norm ν x = t' ν x * invScaleC ν := by simp [t'Norm, hν]
      have hβEq : βLow ν = β ν := by simp [βLow, hν]
      rw [htEq, hβEq, norm_mul, hInvNorm]
      calc
        ‖t' ν x‖ * ∏ j, (s j)⁻¹ ^ ν j ≤
            (β ν * ∏ j, s j ^ ν j) * ∏ j, (s j)⁻¹ ^ ν j :=
              mul_le_mul_of_nonneg_right ht'n hinv.le
        _ = β ν := by
          calc
            (β ν * ∏ j, s j ^ ν j) * ∏ j, (s j)⁻¹ ^ ν j =
                β ν * ((∏ j, (s j)⁻¹ ^ ν j) * ∏ j, s j ^ ν j) := by ring
            _ = β ν := by rw [hcancel]; simp
    · simp [t'Norm, βLow, hν]
  have httNormBound (ν : AdditiveFastIndex S) :
      ‖tNorm ν x - t'Norm ν x‖ ≤ δLow ν := by
    by_cases hν : ν < μ
    · have httn := htt ν hν
      have hinv := hInvRealPos ν
      have hcancel := real_fast_scale_cancel s hs ν
      have hdiff : tNorm ν x - t'Norm ν x =
          (t ν x - t' ν x) * invScaleC ν := by
        simp [tNorm, t'Norm, hν]
        ring
      have hδEq : δLow ν = δ ν := by simp [δLow, hν]
      rw [hdiff, hδEq, norm_mul, hInvNorm]
      calc
        ‖t ν x - t' ν x‖ * ∏ j, (s j)⁻¹ ^ ν j ≤
            (δ ν * ∏ j, s j ^ ν j) * ∏ j, (s j)⁻¹ ^ ν j :=
              mul_le_mul_of_nonneg_right (httn) hinv.le
        _ = δ ν := by
          calc
            (δ ν * ∏ j, s j ^ ν j) * ∏ j, (s j)⁻¹ ^ ν j =
                δ ν * ((∏ j, (s j)⁻¹ ^ ν j) * ∏ j, s j ^ ν j) := by ring
            _ = δ ν := by rw [hcancel]; simp
    · simp [tNorm, t'Norm, δLow, hν]

  let Fcomp : MvPolynomial (Fin (n + 1)) ℂ := finiteFastPolynomial N fieldNorm
  let Freal : MvPolynomial (Fin (n + 1)) ℝ := realFastPolynomial N F
  let Tcomp : MvPolynomial (Fin n) ℂ := finiteFastPolynomial N (fun ν => tNorm ν x)
  let T'comp : MvPolynomial (Fin n) ℂ := finiteFastPolynomial N (fun ν => t'Norm ν x)
  let Bpoly : MvPolynomial (Fin n) ℝ := realFastPolynomial N βLow
  let Dpoly : MvPolynomial (Fin n) ℝ := realFastPolynomial N δLow
  have hFmajor : ∀ a, ‖Fcomp.coeff a‖ ≤ Freal.coeff a := by
    intro a
    exact finiteFastPolynomial_coeff_le N fieldNorm F hfieldNormBound a
  have hTmajor : ∀ a, ‖Tcomp.coeff a‖ ≤ Bpoly.coeff a := by
    intro a
    exact finiteFastPolynomial_coeff_le N (fun ν => tNorm ν x) βLow htNormBound a
  have hT'major : ∀ a, ‖T'comp.coeff a‖ ≤ Bpoly.coeff a := by
    intro a
    exact finiteFastPolynomial_coeff_le N (fun ν => t'Norm ν x) βLow ht'NormBound a
  have hsubT : Tcomp - T'comp = finiteFastPolynomial N
      (fun ν => tNorm ν x - t'Norm ν x) := by
    dsimp [Tcomp, T'comp]
    rw [finiteFastPolynomial_sub]
  have hDmajor : ∀ a, ‖(Tcomp - T'comp).coeff a‖ ≤ Dpoly.coeff a := by
    intro a
    rw [hsubT]
    exact finiteFastPolynomial_coeff_le N (fun ν => tNorm ν x - t'Norm ν x)
      δLow httNormBound a
  have hpolyBound := norm_coeff_substitution_difference_le Fcomp Freal Tcomp T'comp
    Bpoly Dpoly hFmajor hTmajor hT'major hDmajor m

  let normComp : ℂ :=
    (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin (n + 1) =>
        if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else Tcomp) Fcomp).coeff m
  let normComp' : ℂ :=
    (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin (n + 1) =>
        if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T'comp) Fcomp).coeff m
  have hnormalized : ‖normComp - normComp'‖ ≤
      residualCompositionLinear S F βLow δLow μ := by
    dsimp [normComp, normComp', Fcomp, Freal, Bpoly, Dpoly]
    simpa [residualCompositionLinear, n, N, m, βLow, δLow] using hpolyBound

  let scaleC : Fin n → ℂ := fun j => (s j : ℂ)
  let scaleFactor : ℂ := ∏ j, scaleC j ^ μ j
  have hfscale : (fun α => fieldNorm α * ∏ j, scaleC j ^ α (Fin.castAdd 1 j)) =
      fieldCoeff := by
    funext α
    dsimp [fieldNorm, invScaleC, scaleC]
    calc
      (fieldCoeff α * (∏ j, ((s j : ℂ)⁻¹) ^ α (Fin.castAdd 1 j))) *
          ∏ j, (s j : ℂ) ^ α (Fin.castAdd 1 j) =
        fieldCoeff α *
          ((∏ j, ((s j : ℂ)⁻¹) ^ α (Fin.castAdd 1 j)) *
            ∏ j, (s j : ℂ) ^ α (Fin.castAdd 1 j)) := by ring
      _ = fieldCoeff α := by
        rw [complex_fast_scale_cancel s hs (fun j => α (Fin.castAdd 1 j))]
        simp
  have htScale : (fun ν => tNorm ν x * ∏ j, scaleC j ^ ν j) =
      (fun ν => tLow ν x) := by
    funext ν
    by_cases hν : ν < μ
    · have hcancel := hInvCancel ν
      simp only [tNorm, tLow, if_pos hν]
      dsimp [invScaleC, scaleC]
      calc
        (t ν x * (∏ j, ((s j : ℂ)⁻¹) ^ ν j)) * ∏ j, (s j : ℂ) ^ ν j =
            t ν x * ((∏ j, ((s j : ℂ)⁻¹) ^ ν j) * ∏ j, (s j : ℂ) ^ ν j) := by ring
        _ = t ν x := by rw [hcancel]; simp
    · simp [tNorm, tLow, hν]
  have ht'Scale : (fun ν => t'Norm ν x * ∏ j, scaleC j ^ ν j) =
      (fun ν => t'Low ν x) := by
    funext ν
    by_cases hν : ν < μ
    · have hcancel := hInvCancel ν
      simp only [t'Norm, t'Low, if_pos hν]
      dsimp [invScaleC, scaleC]
      calc
        (t' ν x * (∏ j, ((s j : ℂ)⁻¹) ^ ν j)) * ∏ j, (s j : ℂ) ^ ν j =
            t' ν x * ((∏ j, ((s j : ℂ)⁻¹) ^ ν j) * ∏ j, (s j : ℂ) ^ ν j) := by ring
        _ = t' ν x := by rw [hcancel]; simp
    · simp [t'Norm, t'Low, hν]
  have hscaleComp : additiveBCompositionCoefficient G S upper q R tLow μ x =
      scaleFactor * normComp := by
    change (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩
        else finiteFastPolynomial N (fun ν => tLow ν x))
      (finiteFastPolynomial N fieldCoeff)).coeff m =
        scaleFactor * (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩
            else Tcomp) Fcomp).coeff m
    rw [← hfscale, ← htScale]
    simpa [n, N, m, Fcomp, Tcomp] using
      (finiteFastComposition_scaled (n := n) (N := N) fieldNorm
        (fun ν => tNorm ν x) scaleC m)
  have hscaleComp' : additiveBCompositionCoefficient G S upper q R t'Low μ x =
      scaleFactor * normComp' := by
    change (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩
        else finiteFastPolynomial N (fun ν => t'Low ν x))
      (finiteFastPolynomial N fieldCoeff)).coeff m =
        scaleFactor * (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩
            else T'comp) Fcomp).coeff m
    rw [← hfscale, ← ht'Scale]
    simpa [n, N, m, Fcomp, T'comp] using
      (finiteFastComposition_scaled (n := n) (N := N) fieldNorm
        (fun ν => t'Norm ν x) scaleC m)
  have hdiffEq :
      additiveBCompositionCoefficient G S upper q R t μ x -
        additiveBCompositionCoefficient G S upper q R t' μ x =
        scaleFactor * (normComp - normComp') := by
    rw [hcongr, hcongr', hscaleComp, hscaleComp']
    ring
  have hscaleNorm : ‖scaleFactor‖ = ∏ j, s j ^ μ j := by
    dsimp [scaleFactor, scaleC]
    exact norm_complex_fast_scale s hs μ
  have hscaleNonneg : 0 ≤ ∏ j, s j ^ μ j := le_of_lt (hScaleRealPos μ)
  calc
    ‖additiveBCompositionCoefficient G S upper q R t μ x -
        additiveBCompositionCoefficient G S upper q R t' μ x‖ =
        (∏ j, s j ^ μ j) * ‖normComp - normComp'‖ := by
          rw [hdiffEq, norm_mul, hscaleNorm]
    _ ≤ (∏ j, s j ^ μ j) * residualCompositionLinear S F βLow δLow μ :=
        mul_le_mul_of_nonneg_left hnormalized hscaleNonneg

end Hilbert16.AdditiveB
