import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateTaylorPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
/-!
# Locality of fiber compositions
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private def fiberLastSubst {n : ℕ} (T : MvPolynomial (Fin (n + 1)) ℂ) :
    Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := fun i =>
  if h : i.val < n then MvPolynomial.X ⟨i.val, Nat.lt_succ_of_lt h⟩ else T

private theorem fiber_eval₂_monomial {n : ℕ} (T : MvPolynomial (Fin (n + 1)) ℂ)
    (ν : Fin (n + 1) →₀ ℕ) (c : ℂ) :
    (MvPolynomial.eval₂Hom MvPolynomial.C (fiberLastSubst T)
      (MvPolynomial.monomial ν c)) =
      MvPolynomial.monomial (ν.erase (Fin.last n)) c * T ^ ν (Fin.last n) := by
  classical
  let f := ν.erase (Fin.last n)
  have hmon : MvPolynomial.monomial f c =
      MvPolynomial.C c * ∏ i : Fin n,
        MvPolynomial.X (Fin.castSucc i) ^ ν (Fin.castSucc i) := by
    rw [MvPolynomial.monomial_eq]
    rw [Finsupp.prod_fintype f (fun i e => MvPolynomial.X i ^ e) (by intro i; simp)]
    rw [Fin.prod_univ_castSucc]
    simp [f, Fin.castSucc_ne_last]
  calc
    (MvPolynomial.eval₂Hom MvPolynomial.C (fiberLastSubst T)
      (MvPolynomial.monomial ν c)) =
        MvPolynomial.C c * (∏ i : Fin n,
          MvPolynomial.X (Fin.castSucc i) ^ ν (Fin.castSucc i)) *
            T ^ ν (Fin.last n) := by
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
      rw [Finsupp.prod_fintype ν (fun i e => fiberLastSubst T i ^ e) (by intro i; simp)]
      rw [Fin.prod_univ_castSucc]
      simp [fiberLastSubst]
      ac_rfl
    _ = MvPolynomial.monomial f c * T ^ ν (Fin.last n) := by rw [← hmon]

private theorem fiber_coeff_pow_congr {n : ℕ}
    (T T' : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ)
    (hT : ∀ a : Fin n →₀ ℕ, a ≤ m → T.coeff a = T'.coeff a) :
    ∀ k (a : Fin n →₀ ℕ), a ≤ m → (T ^ k).coeff a = (T' ^ k).coeff a := by
  classical
  intro k
  induction k with
  | zero =>
      intro a ha
      simp
  | succ k ih =>
      intro a ha
      rw [pow_succ, MvPolynomial.coeff_mul, pow_succ, MvPolynomial.coeff_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have hpadd : p.1 + p.2 = a := by
        simpa only [Finset.HasAntidiagonal.mem_antidiagonal] using hp
      have hp1 : p.1 ≤ a := by rw [← hpadd]; exact le_add_right le_rfl
      have hp2 : p.2 ≤ a := by rw [← hpadd]; exact le_add_left le_rfl
      rw [ih p.1 (hp1.trans ha), hT p.2 (hp2.trans ha)]

private theorem fiber_eval₂_coeff_congr {n : ℕ}
    (W W' T T' : MvPolynomial (Fin (n + 1)) ℂ) (m : Fin (n + 1) →₀ ℕ)
    (hW : ∀ ν : Fin (n + 1) →₀ ℕ,
      ν.erase (Fin.last n) ≤ m → W.coeff ν = W'.coeff ν)
    (hT : ∀ a : Fin (n + 1) →₀ ℕ, a ≤ m → T.coeff a = T'.coeff a) :
    (MvPolynomial.eval₂Hom MvPolynomial.C (fiberLastSubst T) W).coeff m =
      (MvPolynomial.eval₂Hom MvPolynomial.C (fiberLastSubst T') W').coeff m := by
  classical
  let U := W.support ∪ W'.support
  have hWsum : W = ∑ ν ∈ U, MvPolynomial.monomial ν (W.coeff ν) := by
    calc
      W = ∑ ν ∈ W.support, MvPolynomial.monomial ν (W.coeff ν) := W.as_sum
      _ = ∑ ν ∈ U, MvPolynomial.monomial ν (W.coeff ν) := by
        apply Finset.sum_subset Finset.subset_union_left
        intro ν hν hnot
        simp [MvPolynomial.notMem_support_iff.mp hnot]
  have hW'sum : W' = ∑ ν ∈ U, MvPolynomial.monomial ν (W'.coeff ν) := by
    calc
      W' = ∑ ν ∈ W'.support, MvPolynomial.monomial ν (W'.coeff ν) := W'.as_sum
      _ = ∑ ν ∈ U, MvPolynomial.monomial ν (W'.coeff ν) := by
        apply Finset.sum_subset (by
          intro ν hν
          exact Finset.mem_union_right _ hν)
        intro ν hν hnot
        simp [MvPolynomial.notMem_support_iff.mp hnot]
  rw [hWsum, hW'sum, map_sum, MvPolynomial.coeff_sum, map_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro ν hν
  let f := ν.erase (Fin.last n)
  by_cases hf : f ≤ m
  · have hpow := fiber_coeff_pow_congr T T' m hT (ν (Fin.last n))
      (m - f) (by exact tsub_le_self)
    rw [fiber_eval₂_monomial, fiber_eval₂_monomial,
      MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
    simp [f, hf, hpow, hW ν hf]
  · rw [fiber_eval₂_monomial, fiber_eval₂_monomial,
      MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
    simp [f, hf]

private theorem mixedStateTaylorPolynomial_coeff_formula (S : MixedSpec)
    (F : MixedFastIndex S → ℂ → ℂ) (N : ℕ)
    (a : Fin (S.left.count + S.right.count + 1) →₀ ℕ) :
    (mixedStateTaylorPolynomial S F N).coeff a =
      if ∑ i, a i ≤ N then
        iteratedDeriv (a (Fin.last (S.left.count + S.right.count)))
          (F (fun i => a (Fin.castAdd 1 i))) 0 /
            ((a (Fin.last (S.left.count + S.right.count))).factorial : ℂ)
      else 0 := by
  simp [mixedStateTaylorPolynomial, Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]

private theorem mixedFiberPolynomial_coeff_formula (S : MixedSpec)
    (φ : MixedFastIndex S → ℂ) (t : ℕ → MixedFastIndex S → ℂ) (N : ℕ)
    (a : Fin (S.left.count + S.right.count + 1) →₀ ℕ) :
    (mixedFiberPolynomial S φ t N).coeff a =
      if ∑ i, a i ≤ N then
        (if a (Fin.last (S.left.count + S.right.count)) = 0 then
          φ (fun i => a (Fin.castAdd 1 i))
        else t (a (Fin.last (S.left.count + S.right.count)))
          (fun i => a (Fin.castAdd 1 i)))
      else 0 := by
  simp [mixedFiberPolynomial, Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]

/- Proof sketch. Unfold `mixedFiberComposition` with `N = m + additiveFastDegree μ`; the
coefficient is taken at the joint index `Fin.append μ (fun _ => m)`. As in
`mixedStateComposition_congr`: the Taylor polynomial is a finite sum of monomials
`(κ, j) ↦ C (iteratedDeriv j (F κ) 0 / j!) * X^κ * P ^ j` (fast variables kept, last one
replaced by `P = mixedFiberPolynomial S φ t N`); only rows with `κ ≤ μ` contribute to the
coefficient at `(μ, m)`, and the coefficient of `P ^ j` at an index `≤ (μ, m)` only reads
`P.coeff (ν, k)` with `ν ≤ μ`, `k ≤ m`. By `finiteFastPolynomial_coeff` that coefficient is
`φ ν` for `k = 0` and `t k ν` for `k ≥ 1`; use `hφ` and `ht`. -/
/-- A coefficient of a fiber composition only reads the Taylor rows, the graph
coefficients and the fibers at smaller indices and orders. -/
theorem mixedFiberComposition_congr (S : MixedSpec) {F F' : MixedFastIndex S → ℂ → ℂ}
    {φ φ' : MixedFastIndex S → ℂ} {t t' : ℕ → MixedFastIndex S → ℂ} {m : ℕ}
    {μ : MixedFastIndex S}
    (hF : ∀ κ, κ ≤ μ → ∀ j, iteratedDeriv j (F κ) 0 = iteratedDeriv j (F' κ) 0)
    (hφ : ∀ ν, ν ≤ μ → φ ν = φ' ν)
    (ht : ∀ k, 1 ≤ k → k ≤ m → ∀ ν, ν ≤ μ → t k ν = t' k ν) :
    mixedFiberComposition S F φ t m μ = mixedFiberComposition S F' φ' t' m μ := by
  classical
  let n := S.left.count + S.right.count
  let N := m + additiveFastDegree μ
  let q := Finsupp.equivFunOnFinite.symm (Fin.append μ (fun _ : Fin 1 => m))
  let W := mixedStateTaylorPolynomial S F N
  let W' := mixedStateTaylorPolynomial S F' N
  let T := mixedFiberPolynomial S φ t N
  let T' := mixedFiberPolynomial S φ' t' N
  have hqcast (i : Fin n) : q (Fin.castSucc i) = μ i := by
    change Fin.append μ (fun _ : Fin 1 => m) (Fin.castAdd 1 i) = μ i
    exact Fin.append_left _ _ _
  have hqlast : q (Fin.last n) = m := by
    have hidx : Fin.natAdd n (Fin.last 0) = Fin.last n := by
      simpa using (Fin.natAdd_last (n := n) (m := 0))
    change Fin.append μ (fun _ : Fin 1 => m) (Fin.last n) = m
    rw [← hidx, Fin.append_right]
  have hW : ∀ ν : Fin (n + 1) →₀ ℕ, ν.erase (Fin.last n) ≤ q → W.coeff ν = W'.coeff ν := by
    intro ν hν
    let a := Finsupp.equivFunOnFinite ν
    let κ : MixedFastIndex S := fun i => a (Fin.castSucc i)
    let j := a (Fin.last n)
    have hκ : κ ≤ μ := by
      intro i
      have hi := hν (Fin.castSucc i)
      rw [Finsupp.erase_ne (Fin.castSucc_ne_last i)] at hi
      rw [hqcast] at hi
      change (Finsupp.equivFunOnFinite ν) (Fin.castSucc i) ≤ μ i
      exact hi
    rw [mixedStateTaylorPolynomial_coeff_formula, mixedStateTaylorPolynomial_coeff_formula]
    split_ifs with hdeg
    ·
      exact congrArg (fun z : ℂ => z / (j.factorial : ℂ)) (hF κ hκ j)
    · rfl
  have hT : ∀ a : Fin (n + 1) →₀ ℕ, a ≤ q → T.coeff a = T'.coeff a := by
    intro a ha
    let v := Finsupp.equivFunOnFinite a
    let κ : MixedFastIndex S := fun i => v (Fin.castSucc i)
    let k := v (Fin.last n)
    have hκ : κ ≤ μ := by
      intro i
      have hi := ha (Fin.castSucc i)
      rw [hqcast] at hi
      change (Finsupp.equivFunOnFinite a) (Fin.castSucc i) ≤ μ i
      exact hi
    have hk : k ≤ m := by
      have hi := ha (Fin.last n)
      rw [hqlast] at hi
      change (Finsupp.equivFunOnFinite a) (Fin.last n) ≤ m
      exact hi
    rw [mixedFiberPolynomial_coeff_formula, mixedFiberPolynomial_coeff_formula]
    split_ifs with hdeg hk0
    · exact hφ κ hκ
    · have hkpos : 1 ≤ k := by
        apply Nat.one_le_iff_ne_zero.mpr
        simpa [k, v] using hk0
      change t k κ = t' k κ
      exact ht k hkpos hk κ hκ
    · rfl
  change (MvPolynomial.eval₂Hom MvPolynomial.C (fiberLastSubst T) W).coeff q =
    (MvPolynomial.eval₂Hom MvPolynomial.C (fiberLastSubst T') W').coeff q
  exact fiber_eval₂_coeff_congr W W' T T' q hW hT

end Hilbert16.MixedLayers
