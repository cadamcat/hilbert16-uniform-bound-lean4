import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateTaylorPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
/-!
# Strict locality of state compositions without a fast-constant row
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem eval₂Hom_monomial_last {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (d : Fin (n + 1) →₀ ℕ) (r : ℂ) :
    MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)
        (MvPolynomial.monomial d r) =
      MvPolynomial.C r *
        (MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm (fun i : Fin n => d (Fin.castAdd 1 i))) 1 *
          P ^ d (Fin.last n)) := by
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_pow, Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.is_lt, ↓reduceDIte,
    dif_neg (lt_irrefl n)]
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

/- Proof sketch. As in `mixedStateComposition_congr`, the coefficient at `μ` is a finite
sum over Taylor monomials `(κ, j)` of `T κ j * (X^κ * P ^ j).coeff μ` with
`P = finiteFastPolynomial N φ`. The row `κ = 0` vanishes by `hF`. For `κ ≠ 0`,
`(X^κ * P^j).coeff μ = (P^j).coeff (μ - κ)` when `κ ≤ μ` (else `0`), and `(P ^ j).coeff ν`
for `ν ≤ μ - κ` only reads `P.coeff ρ` with `ρ ≤ μ - κ`; such `ρ` satisfy `ρ ≤ μ` and
`ρ ≠ μ` (some coordinate of `κ` is positive). Conclude with `hφ`. -/
/-- Without a fast-constant Taylor row, a coefficient of a state composition
does not read the substituted coefficient at the same index. -/
theorem mixedStateComposition_congr_strict (S : MixedSpec) {F : MixedFastIndex S → ℂ → ℂ}
    {φ φ' : MixedFastIndex S → ℂ} {μ : MixedFastIndex S}
    (hF : ∀ j, iteratedDeriv j (F 0) 0 = 0) (hφ : ∀ ν, ν ≤ μ → ν ≠ μ → φ ν = φ' ν) :
    mixedStateComposition S F φ μ = mixedStateComposition S F φ' μ := by
  classical
  let n := S.left.count + S.right.count
  let N := additiveFastDegree μ
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  let P : MvPolynomial (Fin n) ℂ := finiteFastPolynomial N φ
  let P' : MvPolynomial (Fin n) ℂ := finiteFastPolynomial N φ'
  let T : MvPolynomial (Fin (n + 1)) ℂ := mixedStateTaylorPolynomial S F N
  let g : Fin (n + 1) → MvPolynomial (Fin n) ℂ := fun i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
  let g' : Fin (n + 1) → MvPolynomial (Fin n) ℂ := fun i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P'
  change (MvPolynomial.eval₂Hom MvPolynomial.C g T).coeff m =
    (MvPolynomial.eval₂Hom MvPolynomial.C g' T).coeff m
  have hcoeff : ∀ ν, ν ≤ m → ν ≠ m → P.coeff ν = P'.coeff ν := by
    intro ν hν hνne
    have hsum : (∑ i : Fin n, ν i) ≤ N := by
      calc
        (∑ i : Fin n, ν i) ≤ ∑ i : Fin n, m i :=
          Finset.sum_le_sum fun i _ => hν i
        _ = N := by simp [m, N, n, additiveFastDegree, Finsupp.equivFunOnFinite]
    have hfun : (fun i : Fin n => ν i) ≤ μ := by
      intro i
      simpa [m, Finsupp.equivFunOnFinite] using hν i
    have hfunne : (fun i : Fin n => ν i) ≠ μ := by
      intro he
      apply hνne
      ext i
      have hi := congrFun he i
      simpa [m, Finsupp.equivFunOnFinite] using hi
    change (finiteFastPolynomial N φ).coeff ν =
      (finiteFastPolynomial N φ').coeff ν
    rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff,
      Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
    rw [if_pos hsum, if_pos hsum]
    exact hφ (fun i => ν i) hfun hfunne
  have hTsum := T.as_sum
  conv_lhs => rw [hTsum, map_sum, MvPolynomial.coeff_sum]
  conv_rhs => rw [hTsum, map_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro d hd
  let k : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i : Fin n => d (Fin.castAdd 1 i))
  let j : ℕ := d (Fin.last n)
  rw [eval₂Hom_monomial_last P d (T.coeff d),
    eval₂Hom_monomial_last P' d (T.coeff d)]
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
  by_cases hkm : k ≤ m
  · rw [if_pos hkm, if_pos hkm]
    by_cases hk0 : k = 0
    · have hc0 : T.coeff d = 0 := by
        change (finiteFastPolynomial N (fun ν : Fin (n + 1) → ℕ =>
          iteratedDeriv (ν (Fin.last n))
            (F (fun i : Fin n => ν (Fin.castAdd 1 i))) 0 /
              ((ν (Fin.last n)).factorial : ℂ))).coeff d = 0
        rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
        by_cases hdegree : (∑ i : Fin (n + 1), d i) ≤ N
        · rw [if_pos hdegree]
          have hfast0 : (fun i : Fin n => d (Fin.castAdd 1 i)) = 0 := by
            have h := congrArg Finsupp.equivFunOnFinite hk0
            simpa [k, Finsupp.equivFunOnFinite] using h
          simp [hfast0, hF]
        · simp [hdegree]
      simp [hc0]
    · have hmSub : m - k ≠ m := by
        intro heq
        apply hk0
        ext i
        have hi : (m - k) i = m i := congrArg (fun a : Fin n →₀ ℕ => a i) heq
        have hki : k i ≤ m i := hkm i
        have hki0 : k i = 0 := by
          have hs : m i - k i = m i := by simpa using hi
          omega
        simpa [hki0]
      rw [pow_coeff_congr_strict hcoeff j (m - k) (tsub_le_self) hmSub]
  · rw [if_neg hkm, if_neg hkm]

end Hilbert16.MixedLayers
