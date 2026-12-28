import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.AdditiveB.LateralDefs
import Hilbert16.AdditiveB.Pending.FormalEquations
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.PrimitiveModels
/-! # The defects of the formal truncations vanish below their order -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma formalPolynomial_coeff_mul_congr {p p' q q' : Polynomial ℂ} {j : ℕ}
    (hp : ∀ k ≤ j, p.coeff k = p'.coeff k)
    (hq : ∀ k ≤ j, q.coeff k = q'.coeff k) :
    (p * q).coeff j = (p' * q').coeff j := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl ?_
  intro ij hij
  have hsum := Finset.mem_antidiagonal.mp hij
  rw [hp ij.1 (by omega), hq ij.2 (by omega)]

private lemma formalTruncation_coeff (a : ℕ → ℂ) (N k : ℕ) :
    (∑ i ∈ Finset.range N, Polynomial.C (a i) * Polynomial.X ^ i).coeff k =
      if k < N then a k else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < N
  · rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro i hi hik
      have hki : k ≠ i := fun h => hik h.symm
      simp [hki]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr hk)).elim
  · have hsum : (∑ i ∈ Finset.range N, if k = i then a i else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hiN : i < N := Finset.mem_range.mp hi
      have hik : k ≠ i := by omega
      simp [hik]
    simpa [hk] using hsum

private lemma residualTruncation_coeff_eq (a : ℕ → ℂ) {J k : ℕ} (hk : k < J) :
    (residualTruncation a J).coeff k = a k := by
  rw [residualTruncation, formalTruncation_coeff]
  simp [hk]

private lemma formalSlowPolynomial_coeff_of_le (a : ℕ → ℂ) (j k : ℕ) (hk : k ≤ j) :
    (formalSlowPolynomial a j).coeff k = a k := by
  rw [formalSlowPolynomial, formalTruncation_coeff]
  simp [Nat.lt_succ_iff.mpr hk]

private lemma formalCoeff_X_mul (p : Polynomial ℂ) (j : ℕ) :
    (Polynomial.X * p).coeff j = if j = 0 then 0 else p.coeff (j - 1) := by
  cases j with
  | zero => simp
  | succ j => simp [Polynomial.coeff_X_mul]

private lemma formalRingFastPolynomial_coeff {R : Type*} [CommSemiring R] {n : ℕ}
    (N : ℕ) (c : (Fin n → ℕ) → R) (m : Fin n →₀ ℕ) :
    (ringFastPolynomial N c).coeff m =
      if ∑ i, m i ≤ N then c (fun i => m i) else 0 := by
  classical
  let S : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  let e (μ : Fin n → Fin (N + 1)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)
  change (∑ μ ∈ S, MvPolynomial.monomial (e μ) (c (fun i => (μ i).val))).coeff m = _
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hN : (∑ i, m i) ≤ N
  · rw [if_pos hN]
    have hmcoord (i : Fin n) : m i ≤ N := by
      calc
        m i ≤ ∑ j : Fin n, m j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
        _ ≤ N := hN
    let μm : Fin n → Fin (N + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hmcoord i)⟩
    have hmem : μm ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [μm] using hN
    have hexp : e μm = m := by
      ext i
      simp [e, μm, Finsupp.equivFunOnFinite]
    have huniq {μ : Fin n → Fin (N + 1)} (he : e μ = m) : μ = μm := by
      funext i
      apply Fin.ext
      have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
      simpa [e, Finsupp.equivFunOnFinite, μm] using hi
    rw [Finset.sum_eq_single μm]
    · simp [hexp, μm]
    · intro μ hμ hne
      have hnot : e μ ≠ m := fun he => hne (huniq he)
      simp [hnot]
    · intro hnot
      exact (hnot hmem).elim
  · rw [if_neg hN]
    apply Finset.sum_eq_zero
    intro μ hμ
    have hμN : (∑ i, (μ i).val) ≤ N := by
      simpa [S] using hμ
    have hnot : e μ ≠ m := by
      intro he
      have hcoord (i : Fin n) : (μ i).val = m i := by
        have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
        simpa [e, Finsupp.equivFunOnFinite] using hi
      have hsum : (∑ i : Fin n, (μ i).val) = ∑ i, m i :=
        Finset.sum_congr rfl (fun i _ => hcoord i)
      rw [hsum] at hμN
      exact hN hμN
    simp [hnot]

private def formalLastVariableSubst {n : ℕ}
    (T : MvPolynomial (Fin n) (Polynomial ℂ)) :
    Fin (n + 1) → MvPolynomial (Fin n) (Polynomial ℂ) := fun i =>
  if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T

private def formalEvaluateLast {n : ℕ} (T : MvPolynomial (Fin n) (Polynomial ℂ))
    (P : MvPolynomial (Fin (n + 1)) (Polynomial ℂ)) :
    MvPolynomial (Fin n) (Polynomial ℂ) :=
  MvPolynomial.eval₂Hom MvPolynomial.C (formalLastVariableSubst T) P

private lemma formalMvPolynomial_coeff_mul_congr {n : ℕ}
    (A A' B B' : MvPolynomial (Fin n) (Polynomial ℂ)) (m : Fin n →₀ ℕ) (j : ℕ)
    (hA : ∀ e k, k ≤ j → (A.coeff e).coeff k = (A'.coeff e).coeff k)
    (hB : ∀ e k, k ≤ j → (B.coeff e).coeff k = (B'.coeff e).coeff k) :
    ((A * B).coeff m).coeff j = ((A' * B').coeff m).coeff j := by
  classical
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul,
    Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl ?_
  intro pq hpq
  exact formalPolynomial_coeff_mul_congr
    (fun k hk => hA pq.1 k hk) (fun k hk => hB pq.2 k hk)

private lemma formalEvaluateLast_coeff_congr {n : ℕ}
    (T T' : MvPolynomial (Fin n) (Polynomial ℂ)) (P : MvPolynomial (Fin (n + 1)) (Polynomial ℂ))
    (j : ℕ)
    (hT : ∀ e k, k ≤ j → (T.coeff e).coeff k = (T'.coeff e).coeff k) :
    ∀ m k, k ≤ j → ((formalEvaluateLast T P).coeff m).coeff k =
      ((formalEvaluateLast T' P).coeff m).coeff k := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
      intro m k hk
      simp [formalEvaluateLast]
  | add P Q hP hQ =>
      intro m k hk
      have hadd : formalEvaluateLast T (P + Q) =
          formalEvaluateLast T P + formalEvaluateLast T Q := by simp [formalEvaluateLast]
      have hadd' : formalEvaluateLast T' (P + Q) =
          formalEvaluateLast T' P + formalEvaluateLast T' Q := by simp [formalEvaluateLast]
      rw [hadd, hadd', MvPolynomial.coeff_add, MvPolynomial.coeff_add,
        Polynomial.coeff_add, Polynomial.coeff_add, hP m k hk, hQ m k hk]
  | mul_X P i hP =>
      intro m k hk
      have hmul : formalEvaluateLast T (P * MvPolynomial.X i) =
          formalEvaluateLast T P * formalEvaluateLast T (MvPolynomial.X i) := by
        simp [formalEvaluateLast]
      have hmul' : formalEvaluateLast T' (P * MvPolynomial.X i) =
          formalEvaluateLast T' P * formalEvaluateLast T' (MvPolynomial.X i) := by
        simp [formalEvaluateLast]
      by_cases hi : i.val < n
      · let iFast : Fin n := ⟨i.val, hi⟩
        have hvar : formalEvaluateLast T (MvPolynomial.X i) = MvPolynomial.X iFast := by
          simp [formalEvaluateLast, formalLastVariableSubst, hi, iFast]
        have hvar' : formalEvaluateLast T' (MvPolynomial.X i) = MvPolynomial.X iFast := by
          simp [formalEvaluateLast, formalLastVariableSubst, hi, iFast]
        rw [hmul, hmul', hvar, hvar']
        exact formalMvPolynomial_coeff_mul_congr
          (formalEvaluateLast T P) (formalEvaluateLast T' P)
          (MvPolynomial.X iFast) (MvPolynomial.X iFast) m k
          (fun e l hl => hP e l (le_trans hl hk))
          (fun e l hl => rfl)
      · have hvar : formalEvaluateLast T (MvPolynomial.X i) = T := by
          simp [formalEvaluateLast, formalLastVariableSubst, hi]
        have hvar' : formalEvaluateLast T' (MvPolynomial.X i) = T' := by
          simp [formalEvaluateLast, formalLastVariableSubst, hi]
        rw [hmul, hmul', hvar, hvar']
        exact formalMvPolynomial_coeff_mul_congr
          (formalEvaluateLast T P) (formalEvaluateLast T' P) T T' m k
          (fun e l hl => hP e l (le_trans hl hk))
          (fun e l hl => hT e l (le_trans hl hk))

private lemma formalRingComposition_coeff_congr {n : ℕ}
    (F : (Fin (n + 1) → ℕ) → Polynomial ℂ)
    (t t' : (Fin n → ℕ) → Polynomial ℂ) (μ : Fin n → ℕ) (j : ℕ)
    (ht : ∀ ν k, k ≤ j → (t ν).coeff k = (t' ν).coeff k) :
    (ringCompositionCoefficient F t μ).coeff j =
      (ringCompositionCoefficient F t' μ).coeff j := by
  classical
  let N := additiveFastDegree μ
  let m := Finsupp.equivFunOnFinite.symm μ
  let T := ringFastPolynomial N t
  let T' := ringFastPolynomial N t'
  have hT : ∀ e k, k ≤ j → (T.coeff e).coeff k = (T'.coeff e).coeff k := by
    intro e k hk
    rw [formalRingFastPolynomial_coeff, formalRingFastPolynomial_coeff]
    by_cases he : (∑ i, e i) ≤ N
    · rw [if_pos he, if_pos he]
      exact ht (fun i => e i) k hk
    · simp [he]
  change ((formalEvaluateLast T (ringFastPolynomial N F)).coeff m).coeff j =
    ((formalEvaluateLast T' (ringFastPolynomial N F)).coeff m).coeff j
  exact formalEvaluateLast_coeff_congr T T' (ringFastPolynomial N F) j hT m j le_rfl

private lemma formalRingConvolution_coeff_congr {n : ℕ}
    (a a' b b' : (Fin n → ℕ) → Polynomial ℂ) (μ : Fin n → ℕ) (j : ℕ)
    (ha : ∀ ν k, k ≤ j → (a ν).coeff k = (a' ν).coeff k)
    (hb : ∀ ν k, k ≤ j → (b ν).coeff k = (b' ν).coeff k) :
    (ringConvolutionCoefficient a b μ).coeff j =
      (ringConvolutionCoefficient a' b' μ).coeff j := by
  classical
  let N := additiveFastDegree μ
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  change ((ringFastPolynomial N a * ringFastPolynomial N b).coeff m).coeff j =
    ((ringFastPolynomial N a' * ringFastPolynomial N b').coeff m).coeff j
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul,
    Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl ?_
  intro pq hpq
  rcases pq with ⟨p, q⟩
  have hpq' : p + q = m := Finset.mem_antidiagonal.mp hpq
  have hsum : ∀ i, p i + q i = μ i := by
    intro i
    have hi : (p + q) i = m i := by rw [hpq']
    rw [Finsupp.add_apply] at hi
    simpa [m, Finsupp.equivFunOnFinite] using hi
  have hdeg_sum : additiveFastDegree (fun i => p i) +
      additiveFastDegree (fun i => q i) = N := by
    unfold additiveFastDegree
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hsum i)
  have hp_le : (∑ i, p i) ≤ N := by
    rw [← hdeg_sum]
    exact Nat.le_add_right _ _
  have hq_le : (∑ i, q i) ≤ N := by
    rw [← hdeg_sum]
    exact Nat.le_add_left _ _
  apply formalPolynomial_coeff_mul_congr
  · intro k hk
    rw [formalRingFastPolynomial_coeff, formalRingFastPolynomial_coeff,
      if_pos hp_le, if_pos hp_le]
    exact ha (fun i => p i) k hk
  · intro k hk
    rw [formalRingFastPolynomial_coeff, formalRingFastPolynomial_coeff,
      if_pos hq_le, if_pos hq_le]
    exact hb (fun i => q i) k hk

/- Proof sketch. Write `c := residualFormalCoeffs S`, `t_ν := residualTruncation (fun i => c true ν i x) J`,
`Z := formalProfiles S x (Fin.last _)` (`‖Z‖ < 1/2` on the field box, so `1 + Z ≠ 0`), `Δ, κ` the
imbalance and power of `μ`, and fix `j < J`.
(1) Truncation congruence: `Polynomial.coeff` at `j` of `ringCompositionCoefficient F t μ` depends only
on the coefficients `≤ j` of the `t_ν` (for constant `F = C ∘ …`): the reduction `ℂ[X] → ℂ[X] / (X^(j+1))`
is a ring hom commuting with `ringFastPolynomial`, `MvPolynomial.eval₂Hom` and `coeff` (or: induct
on products, `Polynomial.coeff_mul` reads only indices `≤ j`). Since `t_ν` and
`formalSlowPolynomial (fun i => c true ν i x) j` agree up to degree `j`, the `j`-th coefficient of the
composition is `residualFormalComposition S c μ j x`; likewise the convolution gives
`residualFormalDrift S c μ j x`.
(2) `coeff j (X * residualTruncation g J) = if j = 0 then 0 else g (j - 1)` and
`coeff j ((C A + C κ * X) * t_μ) = A * c true μ j x + (if j = 0 then 0 else κ * c true μ (j - 1) x)`
(`Polynomial.coeff_X_mul`, `coeff_C_mul`, `finset_sum_coeff`, `coeff_C_mul_X_pow`).
(3) Imbalanced `μ`: `residualFormalCoeffs_eq_next` at `(true, μ, j)` gives
`(Δ (1 + Z)) c true μ j x = Comp_j - Drift_j - (if j = 0 then 0 else formalEuler S (c true μ (j-1)) x -
((j - 1) - κ) c true μ (j - 1) x)`; the coefficient of the defect is
`Euler-part + Δ (1+Z) c_j + κ c_(j-1) - Comp_j + Drift_j = 0`.
(4) Balanced `μ` of positive left charge: `residualFormalCoeffs_eq_next` at `(false, μ, j)` gives
`c false μ j x = residualFormalComposition S c μ j x`, the `j`-th coefficient of the truncated drift,
so the drift defect's coefficient is `0` by (1). -/
/-- The transport defect of the truncation of order `J` of the formal transformation series at an
imbalanced index, and the defect of the truncated balanced drift of positive charge, have no
coefficients below `h^J`: the formal recursion is exactly the vanishing of these coefficients.
Source: `06-additive.tex:262–272,475–493`. -/
theorem residualFormalDefect_coeff_eq_zero (S : AdditiveBSpec) (J : ℕ) (μ : AdditiveFastIndex S)
    (x : AdditiveBSlowArguments S) (hx : x ∈ residualFormalFieldBox S) :
    (additiveImbalance S μ ≠ 0 → ∀ j < J,
      (residualFormalDefect S (residualFormalCoeffs S) J μ x).coeff j = 0) ∧
    (additiveImbalance S μ = 0 → 0 < additiveLeftCharge S μ → ∀ j < J,
      (residualFormalDriftDefect S (residualFormalCoeffs S) J μ x).coeff j = 0) := by
  let c := residualFormalCoeffs S
  constructor
  · intro hImbalance j hj
    let δ : ℂ := (additiveImbalance S μ : ℂ)
    let κ : ℂ := (additiveFastPower S μ : ℂ)
    let z : ℂ := formalProfiles S x (Fin.last S.slow.count)
    have hcomp :
        (ringCompositionCoefficient (fun α => Polynomial.C (residualFormalTaylor S x α))
          (fun ν => residualTruncation (fun i => c true ν i x) J) μ).coeff j =
          residualFormalComposition S c μ j x := by
      unfold residualFormalComposition
      apply formalRingComposition_coeff_congr
      intro ν k hk
      rw [residualTruncation_coeff_eq _ (by omega),
        formalSlowPolynomial_coeff_of_le _ j k hk]
    have hdrift :
        (ringConvolutionCoefficient
          (fun ν => residualTruncation
            (fun i => formalStateDeriv S (c true ν i) x) J)
          (fun ν => residualTruncation (fun i => c false ν i x) J) μ).coeff j =
          residualFormalDrift S c μ j x := by
      unfold residualFormalDrift
      apply formalRingConvolution_coeff_congr
      · intro ν k hk
        rw [residualTruncation_coeff_eq _ (by omega),
          formalSlowPolynomial_coeff_of_le _ j k hk]
      · intro ν k hk
        rw [residualTruncation_coeff_eq _ (by omega),
          formalSlowPolynomial_coeff_of_le _ j k hk]
    have hshift :
        (Polynomial.X * residualTruncation
          (fun i => formalEuler S (c true μ i) x - (i : ℂ) * c true μ i x) J).coeff j =
          if j = 0 then 0 else
            formalEuler S (c true μ (j - 1)) x - ((j - 1 : ℕ) : ℂ) * c true μ (j - 1) x := by
      rw [formalCoeff_X_mul]
      by_cases hj0 : j = 0
      · simp [hj0]
      · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
        have hprev : j - 1 < J := by omega
        simp [hj0, residualTruncation_coeff_eq, hprev]
    have hdiagConst :
        (Polynomial.C (δ * (1 + z)) *
          residualTruncation (fun i => c true μ i x) J).coeff j =
          δ * (1 + z) * c true μ j x := by
      rw [Polynomial.coeff_C_mul, residualTruncation_coeff_eq _ hj]
    have hdiagX :
        ((Polynomial.C κ * Polynomial.X) *
          residualTruncation (fun i => c true μ i x) J).coeff j =
          if j = 0 then 0 else κ * c true μ (j - 1) x := by
      calc
        _ = (Polynomial.C κ * (Polynomial.X *
            residualTruncation (fun i => c true μ i x) J)).coeff j := by ring_nf
        _ = κ * (Polynomial.X *
            residualTruncation (fun i => c true μ i x) J).coeff j :=
          by rw [Polynomial.coeff_C_mul]
        _ = κ * (if j = 0 then 0 else
            (residualTruncation (fun i => c true μ i x) J).coeff (j - 1)) := by
          rw [formalCoeff_X_mul]
        _ = if j = 0 then 0 else κ * c true μ (j - 1) x := by
          by_cases hj0 : j = 0
          · simp [hj0]
          · have hprev : j - 1 < J := by omega
            simp [hj0, residualTruncation_coeff_eq, hprev]
    have hdiag :
        ((Polynomial.C (δ * (1 + z)) + Polynomial.C κ * Polynomial.X) *
          residualTruncation (fun i => c true μ i x) J).coeff j =
          δ * (1 + z) * c true μ j x +
            (if j = 0 then 0 else κ * c true μ (j - 1) x) := by
      rw [add_mul, Polynomial.coeff_add, hdiagConst, hdiagX]
    have hrec : c true μ j x =
        (residualFormalComposition S c μ j x - residualFormalDrift S c μ j x -
          (if j = 0 then 0 else
            formalEuler S (c true μ (j - 1)) x -
              (((j - 1 : ℕ) : ℂ) - κ) * c true μ (j - 1) x)) /
          (δ * (1 + z)) := by
      simpa [residualFormalNext, δ, κ, z, hImbalance] using
        (residualFormalCoeffs_eq_next S true μ j x hx)
    have hprofiles :
        ‖fun i : Fin (S.slow.count + 1) =>
          x (Fin.castAdd (1 + S.ordinaryDimension) i)‖ <
          min S.profileRadius (1 / 2) := by
      simpa [residualFormalFieldBox, additiveBFormalBox] using hx.1
    have hzle : ‖z‖ ≤ ‖fun i : Fin (S.slow.count + 1) =>
        x (Fin.castAdd (1 + S.ordinaryDimension) i)‖ := by
      simpa [z, formalProfiles] using
        (norm_le_pi_norm
          (fun i : Fin (S.slow.count + 1) =>
            x (Fin.castAdd (1 + S.ordinaryDimension) i)) (Fin.last S.slow.count))
    have hzsmall : ‖z‖ < 1 := by
      calc
        ‖z‖ ≤ ‖fun i : Fin (S.slow.count + 1) =>
            x (Fin.castAdd (1 + S.ordinaryDimension) i)‖ := hzle
        _ < min S.profileRadius (1 / 2) := hprofiles
        _ ≤ (1 / 2 : ℝ) := min_le_right _ _
        _ < 1 := by norm_num
    have hz0 : 1 + z ≠ 0 := by
      intro heq
      have hzval : z = -1 := by linear_combination heq
      have hnorm : ‖z‖ = 1 := by rw [hzval]; norm_num
      linarith
    have hδ : δ ≠ 0 := by
      dsimp [δ]
      exact_mod_cast hImbalance
    have hden : δ * (1 + z) ≠ 0 := mul_ne_zero hδ hz0
    have hrecMul : δ * (1 + z) * c true μ j x =
        residualFormalComposition S c μ j x - residualFormalDrift S c μ j x -
          (if j = 0 then 0 else
            formalEuler S (c true μ (j - 1)) x -
              (((j - 1 : ℕ) : ℂ) - κ) * c true μ (j - 1) x) := by
      rw [hrec]
      field_simp [hden]
    change (Polynomial.X * residualTruncation
          (fun i => formalEuler S (c true μ i) x - (i : ℂ) * c true μ i x) J +
        (Polynomial.C (δ * (1 + z)) + Polynomial.C κ * Polynomial.X) *
          residualTruncation (fun i => c true μ i x) J -
        ringCompositionCoefficient
          (fun α => Polynomial.C (residualFormalTaylor S x α))
          (fun ν => residualTruncation (fun i => c true ν i x) J) μ +
        ringConvolutionCoefficient
          (fun ν => residualTruncation
            (fun i => formalStateDeriv S (c true ν i) x) J)
          (fun ν => residualTruncation (fun i => c false ν i x) J) μ).coeff j = 0
    rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_add,
      hshift, hdiag, hcomp, hdrift, hrecMul]
    by_cases hj0 : j = 0
    · simp [hj0]
    · simp [hj0]
      ring
  · intro hBalanced hCharge j hj
    have hcomp :
        (ringCompositionCoefficient (fun α => Polynomial.C (residualFormalTaylor S x α))
          (fun ν => residualTruncation (fun i => c true ν i x) J) μ).coeff j =
          residualFormalComposition S c μ j x := by
      unfold residualFormalComposition
      apply formalRingComposition_coeff_congr
      intro ν k hk
      rw [residualTruncation_coeff_eq _ (by omega),
        formalSlowPolynomial_coeff_of_le _ j k hk]
    have hrec : c false μ j x = residualFormalComposition S c μ j x := by
      simpa [residualFormalNext, hBalanced, hCharge] using
        (residualFormalCoeffs_eq_next S false μ j x hx)
    change (residualTruncation (fun i => c false μ i x) J -
        ringCompositionCoefficient
          (fun α => Polynomial.C (residualFormalTaylor S x α))
          (fun ν => residualTruncation (fun i => c true ν i x) J) μ).coeff j = 0
    rw [Polynomial.coeff_sub, residualTruncation_coeff_eq _ hj, hcomp, hrec]
    simp

end Hilbert16.AdditiveB
