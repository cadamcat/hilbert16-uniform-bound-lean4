import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateTaylorPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
/-!
# Locality of state compositions
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem coeff_pow_congr_le {n : ℕ} (P P' : MvPolynomial (Fin n) ℂ)
    (m : Fin n →₀ ℕ) (hP : ∀ a, a ≤ m → P.coeff a = P'.coeff a) :
    ∀ k a, a ≤ m → (P ^ k).coeff a = (P' ^ k).coeff a := by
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
      have hpadd : p.1 + p.2 = a :=
        (Finset.HasAntidiagonal.mem_antidiagonal (n := a) (a := p)).mp hp
      have hp1 : p.1 ≤ a := by
        rw [← hpadd]
        exact le_add_right le_rfl
      have hp2 : p.2 ≤ a := by
        rw [← hpadd]
        exact le_add_left le_rfl
      rw [ih p.1 (hp1.trans ha), hP p.2 (hp2.trans ha)]

private theorem eval₂_last_monomial {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (ν : Fin (n + 1) →₀ ℕ) (c : ℂ) :
    MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)
        (MvPolynomial.monomial ν c) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))) c *
        P ^ ν (Fin.last n) := by
  classical
  let f : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))
  let g : Fin (n + 1) → MvPolynomial (Fin n) ℂ :=
    fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
  have hcast (i : Fin n) : g (Fin.castSucc i) = MvPolynomial.X i := by
    simp [g]
  have hlast : g (Fin.last n) = P := by
    simp [g]
  have hmon : MvPolynomial.monomial f c =
      MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i) := by
    rw [MvPolynomial.monomial_eq]
    rw [Finsupp.prod_fintype f (fun i e => MvPolynomial.X i ^ e) (by intro i; simp)]
    simp [f, Finsupp.equivFunOnFinite]
  calc
    MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial ν c) =
        MvPolynomial.C c * (∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i)) *
          P ^ ν (Fin.last n) := by
      rw [MvPolynomial.eval₂Hom_monomial]
      rw [Finsupp.prod_fintype ν (fun i k => g i ^ k) (by intro i; simp)]
      rw [Fin.prod_univ_castSucc]
      simp only [hcast, hlast]
      ac_rfl
    _ = MvPolynomial.monomial f c * P ^ ν (Fin.last n) := by rw [← hmon]

private theorem finiteFastPolynomial_eval₂_last_coeff_congr {n N : ℕ}
    (c c' : (Fin (n + 1) → ℕ) → ℂ) (P P' : MvPolynomial (Fin n) ℂ)
    (μ : Fin n → ℕ)
    (hc : ∀ ν, (∀ i, ν (Fin.castSucc i) ≤ μ i) → c ν = c' ν)
    (hP : ∀ a, a ≤ Finsupp.equivFunOnFinite.symm μ → P.coeff a = P'.coeff a) :
    (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)
      (finiteFastPolynomial N c)).coeff (Finsupp.equivFunOnFinite.symm μ) =
    (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P')
      (finiteFastPolynomial N c')).coeff (Finsupp.equivFunOnFinite.symm μ) := by
  classical
  let I : Finset (Fin (n + 1) → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
      (fun v => (∑ i, (v i).val) ≤ N)
  let e (v : Fin (n + 1) → Fin (N + 1)) : Fin (n + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (v i).val)
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  change (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)
      (∑ v ∈ I, MvPolynomial.monomial (e v) (c (fun i => (v i).val)))).coeff m =
    (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P')
      (∑ v ∈ I, MvPolynomial.monomial (e v) (c' (fun i => (v i).val)))).coeff m
  rw [map_sum, MvPolynomial.coeff_sum, map_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro v hv
  let f : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm
    (fun i => (v (Fin.castSucc i)).val)
  by_cases hf : f ≤ m
  · have hc' : c (fun i => (v i).val) = c' (fun i => (v i).val) := by
      apply hc
      intro i
      have hi := hf i
      simpa [f, m, Finsupp.equivFunOnFinite] using hi
    have hpow := coeff_pow_congr_le P P' m hP (v (Fin.last n)) (m - f)
      (tsub_le_self)
    rw [eval₂_last_monomial, eval₂_last_monomial,
      MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
    simp [f, e, hf, hc', hpow]
  · rw [eval₂_last_monomial, eval₂_last_monomial,
      MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
    simp [f, e, hf]

/- Proof sketch. Unfold `mixedStateComposition` and `mixedStateTaylorPolynomial` with
`N = additiveFastDegree μ`. The Taylor polynomial is a finite sum of monomials
`monomial (κ, j) (iteratedDeriv j (F κ) 0 / j!)` (`finiteFastPolynomial`); `eval₂Hom` sends
such a monomial to `C r * X^κ * P ^ j` with `P = finiteFastPolynomial N φ`. Its coefficient
at `μ` vanishes unless `κ ≤ μ` (the coefficient of `X^κ * Q` at `μ` is `Q.coeff (μ - κ)` or
`0`, `MvPolynomial.coeff_X_mul'`/`coeff_monomial_mul'`), so only `κ ≤ μ` rows matter, and
these Taylor coefficients agree by `hF`. The coefficient of `P ^ j` at any `ν ≤ μ` only
reads `P.coeff ρ` for `ρ ≤ ν` (induction on `j`, `coeff_mul`), which agree by
`finiteFastPolynomial_coeff` and `hφ`. -/
/-- A coefficient of a state composition only reads the Taylor rows and the
substituted coefficients at smaller indices. -/
theorem mixedStateComposition_congr (S : MixedSpec) {F F' : MixedFastIndex S → ℂ → ℂ}
    {φ φ' : MixedFastIndex S → ℂ} {μ : MixedFastIndex S}
    (hF : ∀ κ, κ ≤ μ → ∀ j, iteratedDeriv j (F κ) 0 = iteratedDeriv j (F' κ) 0)
    (hφ : ∀ ν, ν ≤ μ → φ ν = φ' ν) :
    mixedStateComposition S F φ μ = mixedStateComposition S F' φ' μ := by
  classical
  let n := S.left.count + S.right.count
  let N := additiveFastDegree μ
  let P : MvPolynomial (Fin n) ℂ := finiteFastPolynomial N φ
  let P' : MvPolynomial (Fin n) ℂ := finiteFastPolynomial N φ'
  let c : (Fin (n + 1) → ℕ) → ℂ := fun ν =>
    iteratedDeriv (ν (Fin.last n)) (F (fun i => ν (Fin.castSucc i))) 0 /
      ((ν (Fin.last n)).factorial : ℂ)
  let c' : (Fin (n + 1) → ℕ) → ℂ := fun ν =>
    iteratedDeriv (ν (Fin.last n)) (F' (fun i => ν (Fin.castSucc i))) 0 /
      ((ν (Fin.last n)).factorial : ℂ)
  have hc : ∀ ν, (∀ i, ν (Fin.castSucc i) ≤ μ i) → c ν = c' ν := by
    intro ν hν
    dsimp [c, c']
    rw [hF (fun i => ν (Fin.castSucc i)) hν (ν (Fin.last n))]
  have hP : ∀ a, a ≤ Finsupp.equivFunOnFinite.symm μ → P.coeff a = P'.coeff a := by
    intro a ha
    have hsum : (∑ i : Fin n, a i) ≤ N := by
      calc
        (∑ i : Fin n, a i) ≤ ∑ i : Fin n, μ i :=
          Finset.sum_le_sum (fun i _ => by
            simpa [Finsupp.equivFunOnFinite] using ha i)
        _ = N := rfl
    change (finiteFastPolynomial N φ).coeff a = (finiteFastPolynomial N φ').coeff a
    rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff, if_pos hsum,
      Hilbert16.OneRateLayers.finiteFastPolynomial_coeff, if_pos hsum]
    apply hφ
    intro i
    simpa [Finsupp.equivFunOnFinite] using ha i
  have hcomp := finiteFastPolynomial_eval₂_last_coeff_congr
    (N := N) c c' P P' μ hc hP
  simpa [mixedStateComposition, mixedStateTaylorPolynomial, n, N, P, P', c, c', Fin.castSucc]
    using hcomp

end Hilbert16.MixedLayers
