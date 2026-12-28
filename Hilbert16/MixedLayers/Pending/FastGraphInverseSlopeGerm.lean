import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateTaylorPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Pending.FieldTaylorAnalytic
import Hilbert16.MixedLayers.Pending.ImbalanceDegreeBound
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open MvPolynomial
open scoped Topology BigOperators ENNReal NNReal

private theorem left_intercept_norm_le_fastImbalanceSize_local (S : MixedSpec)
    (j : Fin S.left.count) :
    ‖(S.left.intercept j : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) := by
  have hsum : ‖(S.left.intercept j : ℂ)‖₊ ≤
      ∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖₊ :=
    Finset.univ.single_le_sum
      (fun i hi => (bot_le : (0 : ℝ≥0) ≤ ‖(S.left.intercept i : ℂ)‖₊))
      (Finset.mem_univ j)
  have hsizeNN : ‖(S.left.intercept j : ℂ)‖₊ ≤ fastImbalanceSize S := by
    unfold fastImbalanceSize
    calc
      _ ≤ ∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖₊ := hsum
      _ ≤ (∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖₊) +
          (1 + ∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖₊) :=
            le_add_of_nonneg_right (by positivity)
      _ = 1 + (∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖₊) +
          ∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖₊ := by ring
  have hsizeR' : (‖(S.left.intercept j : ℂ)‖₊ : ℝ) ≤ (fastImbalanceSize S : ℝ) := by
    exact_mod_cast hsizeNN
  simpa only [coe_nnnorm] using hsizeR'

private theorem right_intercept_norm_le_fastImbalanceSize_local (S : MixedSpec)
    (j : Fin S.right.count) :
    ‖(S.right.intercept j : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) := by
  have hsum : ‖(S.right.intercept j : ℂ)‖₊ ≤
      ∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖₊ :=
    Finset.univ.single_le_sum
      (fun i hi => (bot_le : (0 : ℝ≥0) ≤ ‖(S.right.intercept i : ℂ)‖₊))
      (Finset.mem_univ j)
  have hsizeNN : ‖(S.right.intercept j : ℂ)‖₊ ≤ fastImbalanceSize S := by
    unfold fastImbalanceSize
    calc
      _ ≤ ∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖₊ := hsum
      _ ≤ (1 + ∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖₊) +
          (∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖₊) :=
            le_add_of_nonneg_left (by positivity)
      _ = 1 + (∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖₊) +
          ∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖₊ := by ring
  have hsizeR' : (‖(S.right.intercept j : ℂ)‖₊ : ℝ) ≤ (fastImbalanceSize S : ℝ) := by
    exact_mod_cast hsizeNN
  simpa only [coe_nnnorm] using hsizeR'

private theorem mixedLeftCost_norm_le_degree_local (S : MixedSpec) (μ : MixedFastIndex S) :
    ‖(mixedLeftCost S false μ : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) *
      (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) := by
  unfold mixedLeftCost
  push_cast
  calc
    _ ≤ ∑ j : Fin S.left.count,
        ‖((S.left.intercept j : ℚ) * (μ (Fin.castAdd S.right.count j) : ℚ) : ℂ)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ j : Fin S.left.count,
        (fastImbalanceSize S : ℝ) * (μ (Fin.castAdd S.right.count j) : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [norm_mul]
          have hcast : ((μ (Fin.castAdd S.right.count j) : ℚ) : ℂ) =
              (μ (Fin.castAdd S.right.count j) : ℂ) := by norm_cast
          rw [hcast, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_right
            (left_intercept_norm_le_fastImbalanceSize_local S j) (Nat.cast_nonneg _)
    _ = (fastImbalanceSize S : ℝ) *
        (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) := by
          rw [Finset.mul_sum]

private theorem mixedRightCost_norm_le_degree_local (S : MixedSpec) (μ : MixedFastIndex S) :
    ‖(mixedRightCost S false μ : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) *
      (∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) := by
  unfold mixedRightCost
  push_cast
  calc
    _ ≤ ∑ j : Fin S.right.count,
        ‖((S.right.intercept j : ℚ) * (μ (Fin.natAdd S.left.count j) : ℚ) : ℂ)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ j : Fin S.right.count,
        (fastImbalanceSize S : ℝ) * (μ (Fin.natAdd S.left.count j) : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [norm_mul]
          have hcast : ((μ (Fin.natAdd S.left.count j) : ℚ) : ℂ) =
              (μ (Fin.natAdd S.left.count j) : ℂ) := by norm_cast
          rw [hcast, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_right
            (right_intercept_norm_le_fastImbalanceSize_local S j) (Nat.cast_nonneg _)
    _ = (fastImbalanceSize S : ℝ) *
        (∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) := by
          rw [Finset.mul_sum]

private theorem inverseSlope_imbalance_norm_le_degree_local (S : MixedSpec)
    (μ : MixedFastIndex S) :
    ‖imbW S μ‖ ≤ (fastImbalanceSize S : ℝ) * (additiveFastDegree μ : ℝ) := by
  change ‖(mixedChartImbalance S μ : ℂ)‖ ≤ _
  rw [mixedChartImbalance]
  push_cast
  calc
    _ ≤ ‖(mixedChartRightCharge S μ : ℂ)‖ +
        ‖(mixedChartLeftCharge S μ : ℂ)‖ := norm_sub_le _ _
    _ ≤ (fastImbalanceSize S : ℝ) *
          (∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) +
        (fastImbalanceSize S : ℝ) *
          (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) := by
          exact add_le_add (mixedRightCost_norm_le_degree_local S μ)
            (mixedLeftCost_norm_le_degree_local S μ)
    _ = (fastImbalanceSize S : ℝ) * (additiveFastDegree μ : ℝ) := by
          have hdeg : additiveFastDegree μ =
              (∑ j : Fin S.left.count, μ (Fin.castAdd S.right.count j)) +
                ∑ j : Fin S.right.count, μ (Fin.natAdd S.left.count j) := by
            simp [additiveFastDegree, Fin.sum_univ_add]
          rw [show (additiveFastDegree μ : ℝ) =
                (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) +
                  ∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ) by
                exact_mod_cast hdeg]
          ring

private theorem finiteFastPolynomial_coeff_local {n : ℕ} (N : ℕ)
    (c : (Fin n → ℕ) → ℂ) (m : Fin n →₀ ℕ) :
    (finiteFastPolynomial N c).coeff m =
      if ∑ i, m i ≤ N then c (fun i => m i) else 0 := by
  classical
  let I : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun ν => (∑ i, (ν i).val) ≤ N)
  let e (ν : Fin n → Fin (N + 1)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (ν i).val)
  change (∑ ν ∈ I, MvPolynomial.monomial (e ν) (c (fun i => (ν i).val))).coeff m = _
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : (∑ i, m i) ≤ N
  · rw [if_pos hm]
    have hmcoord (i : Fin n) : m i ≤ N := by
      calc
        m i ≤ ∑ j : Fin n, m j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
        _ ≤ N := hm
    let νm : Fin n → Fin (N + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hmcoord i)⟩
    have hmem : νm ∈ I := by
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [νm] using hm
    have heq : e νm = m := by
      ext i
      simp [e, νm, Finsupp.equivFunOnFinite]
    have huniq {ν : Fin n → Fin (N + 1)} (he : e ν = m) : ν = νm := by
      funext i
      apply Fin.ext
      have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
      simpa [e, Finsupp.equivFunOnFinite, νm] using hi
    rw [Finset.sum_eq_single νm]
    · simp [heq, νm]
    · intro ν hν hne
      have hnot : e ν ≠ m := fun he => hne (huniq he)
      simp [hnot]
    · intro hnot
      exact (hnot hmem).elim
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro ν hν
    have hνN : (∑ i, (ν i).val) ≤ N := by simpa [I] using hν
    have hnot : e ν ≠ m := by
      intro he
      have hcoord (i : Fin n) : (ν i).val = m i := by
        have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
        simpa [e, Finsupp.equivFunOnFinite] using hi
      have hsum : (∑ i : Fin n, (ν i).val) = ∑ i, m i :=
        Finset.sum_congr rfl (fun i _ => hcoord i)
      rw [hsum] at hνN
      exact hm hνN
    simp [hnot]

private theorem coeff_pow_congr_le_local {n : ℕ} (P P' : MvPolynomial (Fin n) ℂ)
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
      have hp1 : p.1 ≤ a := by rw [← hpadd]; exact le_add_right le_rfl
      have hp2 : p.2 ≤ a := by rw [← hpadd]; exact le_add_left le_rfl
      rw [ih p.1 (hp1.trans ha), hP p.2 (hp2.trans ha)]

private theorem eval₂_last_monomial_local {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (ν : Fin (n + 1) →₀ ℕ) (a : ℂ) :
    MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)
        (MvPolynomial.monomial ν a) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))) a *
        P ^ ν (Fin.last n) := by
  classical
  let f : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm
    (fun i => ν (Fin.castSucc i))
  let g : Fin (n + 1) → MvPolynomial (Fin n) ℂ :=
    fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
  have hcast (i : Fin n) : g (Fin.castSucc i) = MvPolynomial.X i := by simp [g]
  have hlast : g (Fin.last n) = P := by simp [g]
  have hmon : MvPolynomial.monomial f a =
      MvPolynomial.C a * ∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i) := by
    rw [MvPolynomial.monomial_eq]
    rw [Finsupp.prod_fintype f (fun i e => MvPolynomial.X i ^ e) (by intro i; simp)]
    simp [f, Finsupp.equivFunOnFinite]
  calc
    MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial ν a) =
        MvPolynomial.C a * (∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i)) *
          P ^ ν (Fin.last n) := by
      rw [MvPolynomial.eval₂Hom_monomial]
      rw [Finsupp.prod_fintype ν (fun i k => g i ^ k) (by intro i; simp)]
      rw [Fin.prod_univ_castSucc]
      simp only [hcast, hlast]
      ac_rfl
    _ = MvPolynomial.monomial f a * P ^ ν (Fin.last n) := by rw [← hmon]

private theorem finiteFastPolynomial_eval₂_last_coeff_congr_local {n N : ℕ}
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
      (fun ν => (∑ i, (ν i).val) ≤ N)
  let e (ν : Fin (n + 1) → Fin (N + 1)) : Fin (n + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (ν i).val)
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  change (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)
      (∑ ν ∈ I, MvPolynomial.monomial (e ν) (c (fun i => (ν i).val)))).coeff m =
    (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P')
      (∑ ν ∈ I, MvPolynomial.monomial (e ν) (c' (fun i => (ν i).val)))).coeff m
  rw [map_sum, MvPolynomial.coeff_sum, map_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro ν hν
  let f : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm
    (fun i => (ν (Fin.castSucc i)).val)
  by_cases hf : f ≤ m
  · have hc' : c (fun i => (ν i).val) = c' (fun i => (ν i).val) := by
      apply hc
      intro i
      have hi := hf i
      simpa [f, m, Finsupp.equivFunOnFinite] using hi
    have hpow := coeff_pow_congr_le_local P P' m hP (ν (Fin.last n)).val (m - f)
      tsub_le_self
    rw [eval₂_last_monomial_local, eval₂_last_monomial_local,
      MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
    simp [f, e, hf, hc', hpow]
  · rw [eval₂_last_monomial_local, eval₂_last_monomial_local,
      MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
    simp [f, e, hf]

private theorem mixedStateComposition_congr_local (S : MixedSpec)
    {F F' : MixedFastIndex S → ℂ → ℂ} {φ φ' : MixedFastIndex S → ℂ}
    {μ : MixedFastIndex S}
    (hF : ∀ κ, κ ≤ μ → ∀ j,
      iteratedDeriv j (F κ) 0 = iteratedDeriv j (F' κ) 0)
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
          Finset.sum_le_sum (fun i _ => by simpa [Finsupp.equivFunOnFinite] using ha i)
        _ = N := by simp [N, n, additiveFastDegree, Finsupp.equivFunOnFinite]
    change (finiteFastPolynomial N φ).coeff a =
      (finiteFastPolynomial N φ').coeff a
    rw [finiteFastPolynomial_coeff_local, finiteFastPolynomial_coeff_local,
      if_pos hsum, if_pos hsum]
    apply hφ
    intro i
    simpa [Finsupp.equivFunOnFinite] using ha i
  have hcomp := finiteFastPolynomial_eval₂_last_coeff_congr_local
    (N := N) c c' P P' μ hc hP
  simpa [mixedStateComposition, mixedStateTaylorPolynomial, n, N, P, P', c, c',
    Fin.castSucc] using hcomp

private theorem analyticOnNhd_coeff_finiteFastPolynomial_joint
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (N : ℕ) (c : (Fin n → ℕ) → E → ℂ)
    (hc : ∀ ν, AnalyticOnNhd ℂ (c ν) U) (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x => (finiteFastPolynomial N (fun ν => c ν x)).coeff m) U := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ ν ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
          (fun ν => (∑ i, (ν i).val) ≤ N),
        fun x => if Finsupp.equivFunOnFinite.symm (fun i => (ν i).val) = m
          then c (fun i => (ν i).val) x else 0) U := by
    apply Finset.analyticOnNhd_sum
    intro ν hν
    by_cases hmatch : Finsupp.equivFunOnFinite.symm (fun i => (ν i).val) = m
    · simpa [hmatch] using hc (fun i => (ν i).val)
    · simpa [hmatch] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  simpa only [finiteFastPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    ← Finset.sum_fn] using hsum

private theorem analyticOnNhd_coeff_mul_family_joint
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (P Q : E → MvPolynomial (Fin n) ℂ)
    (hP : ∀ k, AnalyticOnNhd ℂ (fun x => (P x).coeff k) U)
    (hQ : ∀ k, AnalyticOnNhd ℂ (fun x => (Q x).coeff k) U)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x => (P x * Q x).coeff m) U := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        fun x => (P x).coeff p.1 * (Q x).coeff p.2) U := by
    apply Finset.analyticOnNhd_sum
    intro p hp
    exact (hP p.1).mul (hQ p.2)
  simpa only [← Finset.sum_fn, MvPolynomial.coeff_mul] using hsum

private theorem eval₂Hom_fastLast_monomial_joint {n : ℕ}
    (P : MvPolynomial (Fin n) ℂ) (g : Fin (n + 1) → MvPolynomial (Fin n) ℂ)
    (hg : ∀ i, g (Fin.castSucc i) = MvPolynomial.X i)
    (hlast : g (Fin.last n) = P) (ν : Fin (n + 1) →₀ ℕ) (a : ℂ) :
    MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial ν a) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))) a *
        P ^ ν (Fin.last n) := by
  classical
  let fast := Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))
  have hmon : MvPolynomial.monomial fast a =
      MvPolynomial.C a * ∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i) := by
    rw [MvPolynomial.monomial_eq]
    rw [Finsupp.prod_fintype fast (fun i e => MvPolynomial.X i ^ e) (by intro i; simp)]
    simp [fast, Finsupp.equivFunOnFinite]
  calc
    MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial ν a) =
        MvPolynomial.C a * (∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i)) *
          P ^ ν (Fin.last n) := by
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
      rw [Finsupp.prod_fintype ν (fun i e => g i ^ e) (by intro i; simp)]
      rw [Fin.prod_univ_castSucc]
      simp only [hg, hlast]
      ac_rfl
    _ = MvPolynomial.monomial fast a * P ^ ν (Fin.last n) := by rw [← hmon]

private theorem analyticOnNhd_coeff_eval₂_fastLast_joint
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (N : ℕ) (w : (Fin (n + 1) → ℕ) → E → ℂ) (τ : (Fin n → ℕ) → E → ℂ)
    (hw : ∀ ν, AnalyticOnNhd ℂ (w ν) U) (hτ : ∀ ν, AnalyticOnNhd ℂ (τ ν) U)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ
      (fun x =>
        let P := finiteFastPolynomial N (fun ν => τ ν x)
        let g := fun i : Fin (n + 1) =>
          if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
        (MvPolynomial.eval₂Hom MvPolynomial.C g
          (finiteFastPolynomial N (fun ν => w ν x))).coeff m) U := by
  classical
  let P : E → MvPolynomial (Fin n) ℂ := fun x =>
    finiteFastPolynomial N (fun ν => τ ν x)
  have hP : ∀ k, AnalyticOnNhd ℂ (fun x => (P x).coeff k) U := by
    intro k
    exact analyticOnNhd_coeff_finiteFastPolynomial_joint N τ hτ k
  have hpow : ∀ j k, AnalyticOnNhd ℂ (fun x => ((P x) ^ j).coeff k) U := by
    intro j
    induction j with
    | zero =>
        intro k
        simpa using (analyticOnNhd_const :
          AnalyticOnNhd ℂ (fun _ : E => ((1 : MvPolynomial (Fin n) ℂ).coeff k)) U)
    | succ j ih =>
        intro k
        simpa only [pow_succ] using
          (analyticOnNhd_coeff_mul_family_joint (fun x => (P x) ^ j) P ih hP k)
  let g : E → Fin (n + 1) → MvPolynomial (Fin n) ℂ := fun x i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P x
  have hg (x : E) (i : Fin n) : g x (Fin.castSucc i) = MvPolynomial.X i := by simp [g]
  have hlast (x : E) : g x (Fin.last n) = P x := by simp [g]
  have hterm (ν : Fin (n + 1) → ℕ) : AnalyticOnNhd ℂ
      (fun x =>
        (MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) (w ν x))).coeff m) U := by
    let fast := Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))
    have hmono : ∀ k, AnalyticOnNhd ℂ
        (fun x => (MvPolynomial.monomial fast (w ν x)).coeff k) U := by
      intro k
      by_cases hk : fast = k
      · simpa [hk] using hw ν
      · simpa [hk] using (analyticOnNhd_const :
          AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
    have heval : ∀ x,
        MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) (w ν x)) =
        MvPolynomial.monomial fast (w ν x) * (P x) ^ ν (Fin.last n) := by
      intro x
      simpa [fast] using
        (eval₂Hom_fastLast_monomial_joint (P x) (g x) (hg x) (hlast x)
          (Finsupp.equivFunOnFinite.symm ν) (w ν x))
    have hmul := analyticOnNhd_coeff_mul_family_joint
      (fun x => MvPolynomial.monomial fast (w ν x))
      (fun x => (P x) ^ ν (Fin.last n)) hmono (hpow _) m
    simpa only [← heval] using hmul
  have hsum : AnalyticOnNhd ℂ
      (fun x => (MvPolynomial.eval₂Hom MvPolynomial.C (g x)
        (finiteFastPolynomial N (fun ν => w ν x))).coeff m) U := by
    change AnalyticOnNhd ℂ
      (fun x =>
        (MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (∑ ν ∈ (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
            (fun ν => (∑ i, (ν i).val) ≤ N),
            MvPolynomial.monomial
              (Finsupp.equivFunOnFinite.symm (fun i => (ν i).val))
              (w (fun i => (ν i).val) x))).coeff m) U
    simp only [map_sum, MvPolynomial.coeff_sum, ← Finset.sum_fn]
    apply Finset.analyticOnNhd_sum
    intro ν hν
    exact hterm (fun i => (ν i).val)
  simpa only [P, g] using hsum

private theorem analyticOnNhd_mixedStateComposition_local (S : MixedSpec)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    {F : E → MixedFastIndex S → ℂ → ℂ} {φ : E → MixedFastIndex S → ℂ}
    {μ : MixedFastIndex S}
    (hF : ∀ κ, κ ≤ μ → ∀ j,
      AnalyticOnNhd ℂ (fun x => iteratedDeriv j (F x κ) 0) U)
    (hφ : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (fun x => φ x ν) U) :
    AnalyticOnNhd ℂ (fun x => mixedStateComposition S (F x) (φ x) μ) U := by
  classical
  let F₀ : E → MixedFastIndex S → ℂ → ℂ := fun x κ v => if κ ≤ μ then F x κ v else 0
  let φ₀ : E → MixedFastIndex S → ℂ := fun x ν => if ν ≤ μ then φ x ν else 0
  have hF₀ : ∀ κ j, AnalyticOnNhd ℂ
      (fun x => iteratedDeriv j (F₀ x κ) 0) U := by
    intro κ j
    by_cases hκ : κ ≤ μ
    · simpa [F₀, hκ] using hF κ hκ j
    · simpa [F₀, hκ] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  have hφ₀ : ∀ ν, AnalyticOnNhd ℂ (fun x => φ₀ x ν) U := by
    intro ν
    by_cases hν : ν ≤ μ
    · simpa [φ₀, hν] using hφ ν hν
    · simpa [φ₀, hν] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  have hred : AnalyticOnNhd ℂ
      (fun x => mixedStateComposition S (F₀ x) (φ₀ x) μ) U := by
    let n := S.left.count + S.right.count
    let N := additiveFastDegree μ
    have hw : ∀ ν : Fin (n + 1) → ℕ,
        AnalyticOnNhd ℂ
          (fun x => iteratedDeriv (ν (Fin.last n))
            (F₀ x (fun i => ν (Fin.castAdd 1 i))) 0 /
              ((ν (Fin.last n)).factorial : ℂ)) U := by
      intro ν
      exact (hF₀ (fun i => ν (Fin.castAdd 1 i)) (ν (Fin.last n))).div_const
        (c := ((ν (Fin.last n)).factorial : ℂ))
    have hτ : ∀ ν : Fin n → ℕ, AnalyticOnNhd ℂ (fun x => φ₀ x ν) U := by
      intro ν
      exact hφ₀ ν
    have hh := analyticOnNhd_coeff_eval₂_fastLast_joint N
      (fun ν x => iteratedDeriv (ν (Fin.last n))
        (F₀ x (fun i => ν (Fin.castAdd 1 i))) 0 /
          ((ν (Fin.last n)).factorial : ℂ))
      (fun ν x => φ₀ x ν) hw hτ (Finsupp.equivFunOnFinite.symm μ)
    simpa [mixedStateComposition, mixedStateTaylorPolynomial, n, N] using hh
  have hcongr (x : E) :
      mixedStateComposition S (F x) (φ x) μ =
        mixedStateComposition S (F₀ x) (φ₀ x) μ := by
    apply mixedStateComposition_congr_local S
    · intro κ hκ j
      simp [F₀, hκ]
    · intro ν hν
      simp [φ₀, hν]
  rw [show (fun x => mixedStateComposition S (F x) (φ x) μ) =
      (fun x => mixedStateComposition S (F₀ x) (φ₀ x) μ) from funext hcongr]
  exact hred

private theorem inverseSlope_imbalance_denominator_ne (S : MixedSpec) {c : ℝ}
    (hc : 0 < c) (hcΛ : 2 * c * (fastImbalanceSize S : ℝ) ≤ 1) {D : ℕ}
    {μ : MixedFastIndex S} (hμ : additiveFastDegree μ ≤ D) {z : ℂ}
    (hz : ‖z‖ < c / ((D : ℝ) + 1)) : 1 + imbW S μ * z ≠ 0 := by
  have hΛ : 0 ≤ (fastImbalanceSize S : ℝ) := NNReal.coe_nonneg _
  have hdeg : (additiveFastDegree μ : ℝ) ≤ (D : ℝ) := by exact_mod_cast hμ
  have himb : ‖imbW S μ‖ ≤ (fastImbalanceSize S : ℝ) * (D : ℝ) := by
    calc
      _ ≤ (fastImbalanceSize S : ℝ) * (additiveFastDegree μ : ℝ) :=
        inverseSlope_imbalance_norm_le_degree_local S μ
      _ ≤ _ := mul_le_mul_of_nonneg_left hdeg hΛ
  have hprod : ‖imbW S μ * z‖ ≤
      ((fastImbalanceSize S : ℝ) * (D : ℝ)) * (c / ((D : ℝ) + 1)) := by
    calc
      _ = ‖imbW S μ‖ * ‖z‖ := norm_mul _ _
      _ ≤ ((fastImbalanceSize S : ℝ) * (D : ℝ)) * ‖z‖ :=
        mul_le_mul_of_nonneg_right himb (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hz.le (mul_nonneg hΛ (by positivity))
  have hratio : (D : ℝ) / ((D : ℝ) + 1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < (D : ℝ) + 1)]
    have hD : 0 ≤ (D : ℝ) := by positivity
    nlinarith
  have hcHalf : c * (fastImbalanceSize S : ℝ) ≤ 1 / 2 := by
    nlinarith [hcΛ]
  have hfactor : ((fastImbalanceSize S : ℝ) * (D : ℝ)) *
      (c / ((D : ℝ) + 1)) =
      (c * (fastImbalanceSize S : ℝ)) * ((D : ℝ) / ((D : ℝ) + 1)) := by ring
  have hprodHalf : ‖imbW S μ * z‖ ≤ 1 / 2 := by
    calc
      _ ≤ ((fastImbalanceSize S : ℝ) * (D : ℝ)) *
          (c / ((D : ℝ) + 1)) := hprod
      _ = (c * (fastImbalanceSize S : ℝ)) * ((D : ℝ) / ((D : ℝ) + 1)) := hfactor
      _ ≤ c * (fastImbalanceSize S : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hratio (mul_nonneg hc.le hΛ)
      _ ≤ 1 / 2 := hcHalf
  intro hzero
  have hneg : imbW S μ * z = -1 := by linear_combination hzero
  have hnorm : ‖imbW S μ * z‖ = 1 := by rw [hneg]; norm_num
  rw [hnorm] at hprodHalf
  norm_num at hprodHalf

private def inverseSlopeGraphStepJoint (S : MixedSpec)
    (x : ℂ × FastEndpointOrdinaryPoint S) (φ : MixedFastIndex S → ℂ)
    (μ : MixedFastIndex S) : ℂ :=
  if μ = 0 then 0 else
    mixedStateComposition S (fastField S x.2.2) φ μ *
      (x.1 / (1 + (mixedChartImbalance S μ : ℂ) * x.1))

private def inverseSlopeGraphIterJoint (S : MixedSpec) :
    ℕ → (ℂ × FastEndpointOrdinaryPoint S) → MixedFastIndex S → ℂ
  | 0 => fun _ _ => 0
  | n + 1 => fun x μ =>
      inverseSlopeGraphStepJoint S x (inverseSlopeGraphIterJoint S n x) μ

private theorem inverseSlopeGraphStepJoint_eq (S : MixedSpec)
    (y : FastEndpointOrdinaryPoint S) {z : ℂ} (hz : z ≠ 0)
    (φ : MixedFastIndex S → ℂ) (μ : MixedFastIndex S) :
    inverseSlopeGraphStepJoint S (z, y) φ μ = fastGraphStep S z⁻¹ y.2 φ μ := by
  classical
  by_cases hμ : μ = 0
  · simp [inverseSlopeGraphStepJoint, fastGraphStep, hμ]
  · simp only [inverseSlopeGraphStepJoint, fastGraphStep, ite_eq_right hμ]
    let d : ℂ := (mixedChartImbalance S μ : ℂ)
    change mixedStateComposition S (fastField S y.2) φ μ * (z / (1 + d * z)) =
      mixedStateComposition S (fastField S y.2) φ μ / (d + z⁻¹)
    have hrel : d + z⁻¹ = (1 + d * z) * z⁻¹ := by
      dsimp [d]
      field_simp [hz]
      ring
    have hratio : z / (1 + d * z) = (d + z⁻¹)⁻¹ := by
      by_cases hd : 1 + d * z = 0
      · have hd' : d + z⁻¹ = 0 := by rw [hrel, hd]; simp
        simp [hd, hd']
      · have hd' : d + z⁻¹ ≠ 0 := by
          rw [hrel]
          exact mul_ne_zero hd (inv_ne_zero hz)
        field_simp [hz, hd, hd']
        <;> ring
    calc
      mixedStateComposition S (fastField S y.2) φ μ * (z / (1 + d * z)) =
          mixedStateComposition S (fastField S y.2) φ μ * (d + z⁻¹)⁻¹ := by rw [hratio]
      _ = mixedStateComposition S (fastField S y.2) φ μ / (d + z⁻¹) := by
          rw [div_eq_mul_inv]

private theorem inverseSlopeGraphIterJoint_eq_iterate (S : MixedSpec)
    (x : ℂ × FastEndpointOrdinaryPoint S) (hz : x.1 ≠ 0) :
    ∀ n, inverseSlopeGraphIterJoint S n x =
      (fastGraphStep S x.1⁻¹ x.2.2)^[n] 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      funext μ
      simp only [inverseSlopeGraphIterJoint, Function.iterate_succ_apply']
      calc
        inverseSlopeGraphStepJoint S x (inverseSlopeGraphIterJoint S n x) μ =
            fastGraphStep S x.1⁻¹ x.2.2 (inverseSlopeGraphIterJoint S n x) μ :=
          inverseSlopeGraphStepJoint_eq S x.2 hz _ _
        _ = fastGraphStep S x.1⁻¹ x.2.2 ((fastGraphStep S x.1⁻¹ x.2.2)^[n] 0) μ := by
          rw [ih]

private theorem inverseSlopeGraphIterJoint_analytic (S : MixedSpec)
    (hdamped : S.damped = true) {c : ℝ} (hc : 0 < c)
    (hcΛ : 2 * c * (fastImbalanceSize S : ℝ) ≤ 1) (D : ℕ)
    {U : Set (ℂ × FastEndpointOrdinaryPoint S)}
    (hrad : ∀ x ∈ U, ‖x.1‖ < c / ((D : ℝ) + 1))
    (hη : ∀ x ∈ U,
      ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius) :
    ∀ n μ, additiveFastDegree μ ≤ D →
      AnalyticOnNhd ℂ (fun x => inverseSlopeGraphIterJoint S n x μ) U := by
  classical
  intro n
  induction n with
  | zero =>
      intro μ hμ
      intro x hx
      exact analyticAt_const
  | succ n ih =>
      intro μ hμ
      by_cases hμ0 : μ = 0
      · intro x hx
        simpa [inverseSlopeGraphIterJoint, inverseSlopeGraphStepJoint, hμ0] using
          (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ × FastEndpointOrdinaryPoint S => (0 : ℂ)) x)
      · let φ : (ℂ × FastEndpointOrdinaryPoint S) → MixedFastIndex S → ℂ :=
          fun x κ => if κ ≤ μ then inverseSlopeGraphIterJoint S n x κ else 0
        have hF : ∀ κ, κ ≤ μ → ∀ j, AnalyticOnNhd ℂ
            (fun x => iteratedDeriv j (fastField S x.2.2 κ) 0) U := by
          intro κ hκ j x hx
          by_cases hκ0 : κ = 0
          · simpa [fastField, hκ0] using
              (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ × FastEndpointOrdinaryPoint S => (0 : ℂ)) x)
          · have hT : AnalyticAt ℂ
                (fun η => iteratedDeriv j (mixedChartField S η κ) 0) x.2.2 :=
              mixedChartField_taylor_analytic S hdamped κ j x.2.2 (hη x hx)
            have hproj₁ : AnalyticAt ℂ
                (fun y : ℂ × FastEndpointOrdinaryPoint S => y.2) x := analyticAt_snd
            have hproj₂ : AnalyticAt ℂ
                (fun y : FastEndpointOrdinaryPoint S => y.2) x.2 := analyticAt_snd
            have hη' : AnalyticAt ℂ
                (fun y : ℂ × FastEndpointOrdinaryPoint S =>
                  iteratedDeriv j (mixedChartField S y.2.2 κ) 0) x := by
              have heq : (fun y : ℂ × FastEndpointOrdinaryPoint S =>
                  iteratedDeriv j (mixedChartField S y.2.2 κ) 0) =
                  (fun η : ComplexSpace S.ordinaryDimension =>
                    iteratedDeriv j (mixedChartField S η κ) 0) ∘
                    (fun y : ℂ × FastEndpointOrdinaryPoint S => y.2.2) := by
                funext y
                rfl
              rw [heq]
              have hη'' : AnalyticAt ℂ
                  (fun y : FastEndpointOrdinaryPoint S =>
                    iteratedDeriv j (mixedChartField S y.2 κ) 0) x.2 := by
                have heq' : (fun y : FastEndpointOrdinaryPoint S =>
                    iteratedDeriv j (mixedChartField S y.2 κ) 0) =
                    (fun η : ComplexSpace S.ordinaryDimension =>
                      iteratedDeriv j (mixedChartField S η κ) 0) ∘
                      (fun y : FastEndpointOrdinaryPoint S => y.2) := by
                  funext y
                  rfl
                rw [heq']
                exact hT.comp hproj₂
              exact hη''.comp hproj₁
            simpa [fastField, hκ0] using hη'
        have hφ : ∀ κ, κ ≤ μ → AnalyticOnNhd ℂ (fun x => φ x κ) U := by
          intro κ hκ
          have hdegree : additiveFastDegree κ ≤ additiveFastDegree μ := by
            unfold additiveFastDegree
            exact Finset.sum_le_sum (fun i _ => hκ i)
          have hκD : additiveFastDegree κ ≤ D := hdegree.trans hμ
          have hκanalytic := ih κ hκD
          intro x hx
          simpa [φ, hκ] using hκanalytic x hx
        have hnum : AnalyticOnNhd ℂ
            (fun x => mixedStateComposition S (fastField S x.2.2) (φ x) μ) U :=
          analyticOnNhd_mixedStateComposition_local S hF hφ
        have hfactor : AnalyticOnNhd ℂ
            (fun x => x.1 / (1 + (mixedChartImbalance S μ : ℂ) * x.1)) U := by
          have hfst : AnalyticOnNhd ℂ (fun x : ℂ × FastEndpointOrdinaryPoint S => x.1) U := by
            intro x hx
            exact analyticAt_fst
          have hden : AnalyticOnNhd ℂ
              (fun x : ℂ × FastEndpointOrdinaryPoint S =>
                1 + (mixedChartImbalance S μ : ℂ) * x.1) U := by
            intro x hx
            exact analyticAt_const.add (analyticAt_const.mul analyticAt_fst)
          have hden_ne : ∀ x ∈ U,
              1 + (mixedChartImbalance S μ : ℂ) * x.1 ≠ 0 := by
            intro x hx
            have hlocal := inverseSlope_imbalance_denominator_ne S hc hcΛ hμ (hrad x hx)
            simpa [imbW] using hlocal
          exact hfst.div hden hden_ne
        have hcomposition (x : ℂ × FastEndpointOrdinaryPoint S) :
            mixedStateComposition S (fastField S x.2.2)
                (inverseSlopeGraphIterJoint S n x) μ =
              mixedStateComposition S (fastField S x.2.2) (φ x) μ := by
          apply mixedStateComposition_congr_local S
          · intro κ hκ j
            rfl
          · intro κ hκ
            simp [φ, hκ]
        have hformula :
            (fun x => inverseSlopeGraphIterJoint S (n + 1) x μ) =
              (fun x => mixedStateComposition S (fastField S x.2.2) (φ x) μ *
                (x.1 / (1 + (mixedChartImbalance S μ : ℂ) * x.1))) := by
          funext x
          simp only [inverseSlopeGraphIterJoint, inverseSlopeGraphStepJoint, if_neg hμ0]
          rw [hcomposition x]
        rw [hformula]
        exact hnum.mul hfactor

/-- Each fixed graph coefficient, read in the inverse slope, extends analytically across zero jointly
with the field parameters, on a disk of radius proportional to the reciprocal of its degree.
Source: `08-mixed.tex:816–824,1073–1137`. -/
theorem fastGraph_inverseSlope_germ (S : MixedSpec) (h : S.damped = true) {rv reta c : ℝ}
    (hreta : reta ≤ S.parameterRadius) (hc : 0 < c) (hcΛ : 2 * c * (fastImbalanceSize S : ℝ) ≤ 1)
    (μ : MixedFastIndex S) :
    ∃ g : ℂ × FastEndpointOrdinaryPoint S → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) (c / ((additiveFastDegree μ : ℝ) + 1)) ×ˢ
        fastEndpointOrdinaryRoom S rv reta) ∧
      ∀ z y, z ∈ Metric.ball (0 : ℂ) (c / ((additiveFastDegree μ : ℝ) + 1)) → z ≠ 0 →
        y ∈ fastEndpointOrdinaryRoom S rv reta → g (z, y) = fastGraph S μ (z⁻¹, 0, y.2) := by
  classical
  let D := additiveFastDegree μ
  let U : Set (ℂ × FastEndpointOrdinaryPoint S) :=
    Metric.ball (0 : ℂ) (c / ((D : ℝ) + 1)) ×ˢ fastEndpointOrdinaryRoom S rv reta
  let g : ℂ × FastEndpointOrdinaryPoint S → ℂ :=
    fun x => inverseSlopeGraphIterJoint S (D + 1) x μ
  have hrad : ∀ x ∈ U, ‖x.1‖ < c / ((D : ℝ) + 1) := by
    intro x hx
    simpa [Metric.mem_ball] using hx.1
  have hη : ∀ x ∈ U,
      ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius := by
    intro x hx
    exact lt_of_lt_of_le hx.2.2 hreta
  have hg : AnalyticOnNhd ℂ g U := by
    simpa [g, D] using
      (inverseSlopeGraphIterJoint_analytic S h hc hcΛ D hrad hη (D + 1) μ le_rfl)
  refine ⟨g, ?_, ?_⟩
  · simpa [U] using hg
  · intro z y hz hz0 hy
    have hiterate := inverseSlopeGraphIterJoint_eq_iterate S (z, y) hz0 (D + 1)
    change inverseSlopeGraphIterJoint S (D + 1) (z, y) μ =
      fastGraphCoeff S z⁻¹ y.2 μ
    calc
      inverseSlopeGraphIterJoint S (D + 1) (z, y) μ =
          ((fastGraphStep S z⁻¹ y.2)^[D + 1] 0) μ := by
            exact congrFun hiterate μ
      _ = fastGraphCoeff S z⁻¹ y.2 μ := by rfl

end Hilbert16.MixedLayers
