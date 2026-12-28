import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyMirror
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyRegular
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyTaylor
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.TaylorComp
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.TransferDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.PrimitiveModels
/-! # The triangular recursion of the dummy-charge coefficients of a dummy-charge flow -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-! The dummy radius is a quotient of positive room constants. Its factors are private at the
definition, so the same formula is repeated and identified by definitional equality. -/

private def recursionMixedMajorant {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) : ℝ :=
  T.stateRadius +
    (∑ m ∈ dummyLeftIndices S K,
      (∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n) * T.fastRadius ^ (∑ i, m i)) +
    (∑ n ∈ dummyRightIndices S K,
      (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n) * T.fastRadius ^ (∑ i, n i)) +
    (∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
      T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i))

private lemma recursionMixedMajorant_pos {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) :
    0 < recursionMixedMajorant T K := by
  unfold recursionMixedMajorant
  have h1 : 0 ≤ ∑ m ∈ dummyLeftIndices S K,
      (∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n) * T.fastRadius ^ (∑ i, m i) :=
    Finset.sum_nonneg fun m _ => mul_nonneg
      (tsum_nonneg fun n => mul_nonneg (pow_nonneg T.fastRadius_positive.le _)
        (T.majorant_nonnegative m n))
      (pow_nonneg T.fastRadius_positive.le _)
  have h2 : 0 ≤ ∑ n ∈ dummyRightIndices S K,
      (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n) * T.fastRadius ^ (∑ i, n i) :=
    Finset.sum_nonneg fun n _ => mul_nonneg
      (tsum_nonneg fun m => mul_nonneg (pow_nonneg T.fastRadius_positive.le _)
        (T.majorant_nonnegative m n))
      (pow_nonneg T.fastRadius_positive.le _)
  have h3 : 0 ≤ ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
      T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i) :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ =>
      mul_nonneg (mul_nonneg (T.majorant_nonnegative m n) (pow_nonneg T.fastRadius_positive.le _))
        (pow_nonneg T.fastRadius_positive.le _)
  linarith [T.stateRadius_positive]

private def recursionDriftMajorant {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) : ℝ :=
  1 + ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
    T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i)

private lemma recursionDriftMajorant_pos {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) :
    0 < recursionDriftMajorant T K := by
  unfold recursionDriftMajorant
  have h : 0 ≤ ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
      T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i) :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ =>
      mul_nonneg (mul_nonneg (T.majorant_nonnegative m n) (pow_nonneg T.fastRadius_positive.le _))
        (pow_nonneg T.fastRadius_positive.le _)
  linarith

private def recursionPowerBound (S : AdditiveBSpec) : ℕ :=
  Nat.ceil (passageMargin (additiveBRoomData S))

private def recursionRadiusExp (S : AdditiveBSpec) (K : ℕ) : ℕ :=
  recursionPowerBound S * (K + 1) + 1

private def recursionRadiusConst {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) : ℝ :=
  min (1 / 8)
    (min (T.stateRadius / (128 * recursionMixedMajorant T K))
      (T.stateRadius / (576 * recursionDriftMajorant T K))) /
    (2 : ℝ) ^ (recursionRadiusExp S K)

private lemma recursionRadiusConst_pos {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) :
    0 < recursionRadiusConst T K := by
  unfold recursionRadiusConst
  have hm := recursionMixedMajorant_pos T K
  have hd := recursionDriftMajorant_pos T K
  have hs := T.stateRadius_positive
  refine div_pos (lt_min (by norm_num) (lt_min (div_pos hs (by positivity))
    (div_pos hs (by positivity)))) (pow_pos (by norm_num) _)

private def recursionRadius {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (Q : ℂ) : ℝ :=
  recursionRadiusConst T K / (1 + ‖Q‖) ^ (recursionRadiusExp S K)

private lemma recursionRadius_pos {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (Q : ℂ) :
    0 < recursionRadius T K Q := by
  unfold recursionRadius
  exact div_pos (recursionRadiusConst_pos T K) (pow_pos (by linarith [norm_nonneg Q]) _)

set_option maxHeartbeats 8000000 in
private lemma dummyRadius_eq_recursionRadius {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (Q : ℂ) :
    dummyRadius T K Q = recursionRadius T K Q :=
  rfl

private lemma dummyRadius_pos_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (Q : ℂ) :
    0 < dummyRadius T K Q := by
  rw [dummyRadius_eq_recursionRadius]
  exact recursionRadius_pos T K Q

private lemma outerLeftProfilesB_zero (S : AdditiveBSpec) (q w : ℂ) (e : ComplexSpace S.left.count)
    (j : Fin S.left.count) :
    outerLeftProfilesB S q w e 0 j = 0 := by
  simp [outerLeftProfilesB, (S.left.positive j).ne']

private lemma fastMonomial_eq_zero_of_ne {n : ℕ} (z : ComplexSpace n) (hz : ∀ i, z i = 0)
    (m : Fin n → ℕ) (hm : m ≠ 0) : fastMonomial z m = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  have hi' : m i ≠ 0 := hi
  unfold fastMonomial
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz i, zero_pow hi'])

private lemma driftB_at_zero {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (K : ℕ)
    (upper : Bool) (q₀ R : ℝ) (q Q w : ℂ) (y : AdditiveBBoundedPoint S) (v : ℂ) :
    driftB T K upper q₀ R q Q w y 0 v = 0 := by
  unfold driftB retainedDrift
  refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => ?_
  by_cases hm : m = 0
  · subst hm
    have hcharge : additiveLeftCharge S (Fin.append (0 : Fin S.left.count → ℕ) n) = 0 := by
      simp [additiveLeftCharge]
    rw [T.drift_support upper q₀ R _ _ (Or.inl hcharge), zero_mul, zero_mul]
  · rw [fastMonomial_eq_zero_of_ne _ (outerLeftProfilesB_zero S q w y.2.2.1) m hm, mul_zero, zero_mul]

private lemma cauchyTaylorCoeff_zero_eq_apply {ρ R' : ℝ} (hρ : 0 < ρ) (hR : ρ < R') {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R')) :
    cauchyTaylorCoeff ρ f 0 = f 0 := by
  have hw : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := Metric.mem_ball_self hρ
  have hc : ContinuousOn f (Metric.closedBall (0 : ℂ) ρ) :=
    (hf.continuousOn).mono (Metric.closedBall_subset_ball hR)
  have hd : ∀ x ∈ Metric.ball (0 : ℂ) ρ \ (∅ : Set ℂ), DifferentiableAt ℂ f x := fun x hx =>
    (hf x (Metric.ball_subset_ball hR.le hx.1)).differentiableAt
  have key := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (s := ∅) Set.countable_empty hw hc hd
  unfold cauchyTaylorCoeff
  simpa [smul_eq_mul, sub_zero, pow_one] using key

private lemma coeff_sum_monomial_Icc (m k : ℕ) (a : ℕ → ℂ) :
    (∑ i ∈ Finset.Icc 1 m, Polynomial.monomial i (a i)).coeff k =
      if 1 ≤ k ∧ k ≤ m then a k else 0 := by
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : 1 ≤ k ∧ k ≤ m
  · have hkmem : k ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr hk
    rw [Finset.sum_eq_single_of_mem k hkmem]
    · rw [Polynomial.coeff_monomial, if_pos rfl, if_pos hk]
    · intro i _ hik
      rw [Polynomial.coeff_monomial, if_neg hik]
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Polynomial.coeff_monomial]
    have hik : i ≠ k := by
      intro h
      apply hk
      rw [← h]
      exact Finset.mem_Icc.mp hi
    rw [if_neg hik]

private lemma coeff_sum_monomial_fin (n k : ℕ) (a : ℕ → ℂ) :
    (∑ i : Fin n, Polynomial.monomial ((i : ℕ) + 1) (a ((i : ℕ) + 1))).coeff k =
      if 1 ≤ k ∧ k ≤ n then a k else 0 := by
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · have hlt : k - 1 < n := by omega
    let i0 : Fin n := ⟨k - 1, hlt⟩
    have hi0 : (i0 : ℕ) + 1 = k := by
      have hval : (i0 : ℕ) = k - 1 := rfl
      rw [hval]
      exact Nat.sub_add_cancel hk.1
    rw [Finset.sum_eq_single_of_mem i0 (Finset.mem_univ i0)]
    · rw [Polynomial.coeff_monomial, if_pos hi0, if_pos hk, hi0]
    · intro i _ hik
      rw [Polynomial.coeff_monomial]
      have hne : (i : ℕ) + 1 ≠ k := by
        intro h
        apply hik
        apply Fin.ext
        have hi0v : (i0 : ℕ) = k - 1 := rfl
        omega
      rw [if_neg hne]
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Polynomial.coeff_monomial]
    have hne : (i : ℕ) + 1 ≠ k := by
      intro h
      apply hk
      refine ⟨?_, ?_⟩
      · omega
      · have hi : (i : ℕ) < n := i.isLt
        omega
    rw [if_neg hne]

private lemma coeff_pow_eq_of_coeff_eq_le {p q : Polynomial ℂ} {N : ℕ}
    (h : ∀ i, i ≤ N → p.coeff i = q.coeff i) :
    ∀ l r, r ≤ N → (p ^ l).coeff r = (q ^ l).coeff r := by
  intro l
  induction l with
  | zero =>
    intro r _
    simp [pow_zero]
  | succ l ih =>
    intro r hr
    rw [pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxsum : x.1 + x.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have h1 : x.1 ≤ N := by
      have hx1 : x.1 ≤ r := by omega
      exact hx1.trans hr
    have h2 : x.2 ≤ N := by
      have hx2 : x.2 ≤ r := by omega
      exact hx2.trans hr
    rw [ih x.1 h1, h x.2 h2]

private lemma coeff_series_full_eq_trunc {n ord : ℕ} (hord : ord ≤ n) (a : ℕ → ℂ) {i : ℕ}
    (hi : i ≤ ord) :
    (∑ j : Fin n, Polynomial.monomial ((j : ℕ) + 1) (a ((j : ℕ) + 1))).coeff i =
      (∑ j ∈ Finset.Icc 1 ord, Polynomial.monomial j (a j)).coeff i := by
  rw [coeff_sum_monomial_fin, coeff_sum_monomial_Icc]
  by_cases h1 : 1 ≤ i
  · have hn : 1 ≤ i ∧ i ≤ n := ⟨h1, hi.trans hord⟩
    have hm : 1 ≤ i ∧ i ≤ ord := ⟨h1, hi⟩
    rw [if_pos hn, if_pos hm]
  · have hn : ¬ (1 ≤ i ∧ i ≤ n) := fun h => h1 h.1
    have hm : ¬ (1 ≤ i ∧ i ≤ ord) := fun h => h1 h.1
    rw [if_neg hn, if_neg hm]

private lemma map_flowSeries {n : ℕ} (v : Fin n → ℂ) :
    Polynomial.map (MvPolynomial.eval v) (flowSeries n) =
      ∑ i : Fin n, Polynomial.monomial ((i : ℕ) + 1) (v i) := by
  unfold flowSeries
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_monomial, MvPolynomial.eval_X]

private lemma eval_flowSeries_pow_coeff {n : ℕ} (v : Fin n → ℂ) (l r : ℕ) :
    MvPolynomial.eval v (((flowSeries n) ^ l).coeff r) =
      ((∑ i : Fin n, Polynomial.monomial ((i : ℕ) + 1) (v i)) ^ l).coeff r := by
  rw [← Polynomial.coeff_map (p := (flowSeries n) ^ l) (f := MvPolynomial.eval v) r,
    Polynomial.map_pow, map_flowSeries]

set_option maxHeartbeats 2000000 in
private lemma cauchyTaylor_comp_eq_flowRecursion
    {n : ℕ} {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) {c₀ : ℂ} {F : ℂ → ℂ → ℂ} {g : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ (fun Pv : ℂ × ℂ => F Pv.1 Pv.2)
      (Metric.ball (0 : ℂ) (2 * ρ) ×ˢ Metric.ball c₀ s))
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) (2 * ρ)))
    (hgc : ∀ P ∈ Metric.ball (0 : ℂ) (2 * ρ), ‖g P - c₀‖ ≤ s / 2)
    (hF0 : ∀ v ∈ Metric.ball c₀ s, F 0 v = 0)
    (k : Fin n) :
    cauchyTaylorCoeff ρ (fun P => F P (g P)) ((k : ℕ) + 1) =
      MvPolynomial.eval (fun i : Fin n => cauchyTaylorCoeff ρ g ((i : ℕ) + 1))
        (flowRecursion n (fun j l =>
          iteratedDeriv l (fun v => cauchyTaylorCoeff ρ (fun P => F P v) j) (g 0) /
            (l.factorial : ℂ)) k) := by
  let ord : ℕ := (k : ℕ) + 1
  have hord_def : ord = (k : ℕ) + 1 := rfl
  have hord_le : ord ≤ n := by
    have hk : (k : ℕ) < n := k.isLt
    omega
  let a : ℕ → ℂ := fun i => cauchyTaylorCoeff ρ g i
  let v : Fin n → ℂ := fun i => a ((i : ℕ) + 1)
  let c : ℕ → ℕ → ℂ := fun j l =>
    iteratedDeriv l (fun w => cauchyTaylorCoeff ρ (fun P => F P w) j) (g 0) / (l.factorial : ℂ)
  let full : Polynomial ℂ := ∑ i : Fin n, Polynomial.monomial ((i : ℕ) + 1) (v i)
  let trunc : Polynomial ℂ := ∑ i ∈ Finset.Icc 1 ord, Polynomial.monomial i (a i)
  have hcomp := cauchyTaylorCoeff_comp hρ hF hg hgc ord
  have hg0 : g 0 ∈ Metric.ball c₀ s := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * ρ) := Metric.mem_ball_self (by linarith)
    exact lt_of_le_of_lt (hgc 0 h0) (by linarith : s / 2 < s)
  have hslice0 : EqOn (fun w => cauchyTaylorCoeff ρ (fun P => F P w) 0) (fun _ => (0 : ℂ))
      (Metric.ball c₀ s) := by
    intro w hw
    have hslice : AnalyticOnNhd ℂ (fun P => F P w) (Metric.ball (0 : ℂ) (2 * ρ)) := by
      intro P hP
      have hmem : (P, w) ∈ Metric.ball (0 : ℂ) (2 * ρ) ×ˢ Metric.ball c₀ s := ⟨hP, hw⟩
      exact (hF (P, w) hmem).comp₂ analyticAt_id analyticAt_const
    calc (fun w => cauchyTaylorCoeff ρ (fun P => F P w) 0) w
        = cauchyTaylorCoeff ρ (fun P => F P w) 0 := rfl
      _ = (fun P => F P w) 0 :=
          cauchyTaylorCoeff_zero_eq_apply hρ (by linarith : ρ < 2 * ρ) hslice
      _ = 0 := hF0 w hw
      _ = (fun _ => (0 : ℂ)) w := rfl
  have hc0 : ∀ l, c 0 l = 0 := by
    intro l
    have hder := hslice0.iteratedDeriv_of_isOpen Metric.isOpen_ball l hg0
    unfold c
    rw [hder, iteratedDeriv_fun_const_zero, zero_div]
  rw [hcomp]
  have hdrop :
      (∑ j ∈ Finset.range (ord + 1), ∑ l ∈ Finset.range (ord - j + 1),
        c j l * (trunc ^ l).coeff (ord - j)) =
        ∑ j ∈ Finset.Icc 1 ord, ∑ l ∈ Finset.range (ord - j + 1),
          c j l * (trunc ^ l).coeff (ord - j) := by
    have hinsert : Finset.range (ord + 1) = insert 0 (Finset.Icc 1 ord) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0not : 0 ∉ Finset.Icc 1 ord := by
      intro h
      have := Finset.mem_Icc.mp h
      omega
    rw [hinsert, Finset.sum_insert h0not]
    have hzero : (∑ l ∈ Finset.range (ord - 0 + 1), c 0 l * (trunc ^ l).coeff (ord - 0)) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [hc0 l, zero_mul]
    rw [hzero, zero_add]
  rw [hdrop]
  have heval :
      MvPolynomial.eval v (flowRecursion n c k) =
        ∑ j ∈ Finset.Icc 1 ord, ∑ l ∈ Finset.range (ord - j + 1),
          c j l * (trunc ^ l).coeff (ord - j) := by
    have hbody : flowRecursion n c k =
        ∑ j ∈ Finset.Icc 1 ord, ∑ l ∈ Finset.range (ord - j + 1),
          MvPolynomial.C (c j l) * ((flowSeries n) ^ l).coeff (ord - j) := by
      unfold flowRecursion
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ (k : ℕ) + 1 := by
        simpa [hord_def] using (Finset.mem_Icc.mp hj).2
      have hnat : (k : ℕ) + 2 - j = (k : ℕ) + 1 - j + 1 := by omega
      have hrange : Finset.range ((k : ℕ) + 2 - j) = Finset.range (ord - j + 1) := by
        rw [hnat, hord_def]
      rw [hrange]
    rw [hbody, map_sum (MvPolynomial.eval v)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum (MvPolynomial.eval v)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul (MvPolynomial.eval v), MvPolynomial.eval_C]
    have hle : ord - j ≤ ord := Nat.sub_le _ _
    rw [eval_flowSeries_pow_coeff v l (ord - j)]
    have hagree : ∀ i, i ≤ ord → full.coeff i = trunc.coeff i := by
      intro i hi
      exact coeff_series_full_eq_trunc hord_le a hi
    rw [coeff_pow_eq_of_coeff_eq_le hagree l (ord - j) hle]
  rw [← heval]

/-- Above the passage cut, the dummy-charge coefficient of order `k + 1 ≤ n` of a budget-`n` dummy-charge flow is its initial value
plus the integral along the passage of a polynomial in the coefficients of orders `1, …, k`, whose coefficients are the state
derivatives at the pure-left state `u 0 0` of the dummy-charge coefficients of the retained drift.
Proof sketch. `dummyFlow_regular` gives the continuity inputs of `dummyFlow_taylor` and the joint analyticity of the
drift at each passage point `γ t`. By `dummyFlow_taylor` (b), the coefficient of order `k + 1` is the initial one plus
`∫_0^τ γ' t · cauchyTaylorCoeff ρ (fun P => driftB … (γ t) y P (u P t)) (k + 1)`. For fixed `t`, `cauchyTaylorCoeff_comp` with
`F P v := driftB … (γ t) y P v` (analytic on `ball 0 (2ρ) ×ˢ ball centre T.stateRadius`), `g := fun P => u P t` (analytic, within
`T.stateRadius / 2` of the centre, `isDummyTruncatedFlow_iff`), `s := T.stateRadius`. Here `g 0 = u 0 t = u 0 0` (`dummyFlow_taylor` (a) and
`cauchyTaylorCoeff` of order `0` = value at `0`, Cauchy's formula); the term `j = 0` vanishes (`driftB … 0 v = 0`: every retained drift
monomial has positive left charge, `T.drift_support`, `ChargeList.positive`; as `driftB_at_zero` in DummyTaylor.lean); and
`MvPolynomial.eval v ((flowSeries n)^l).coeff m = ((∑_{i ∈ Icc 1 (k+1)} monomial i (v_i))^l).coeff m` for `m ≤ k` (both are the coefficient of
`T^m` of `(∑ v_i T^i)^l`; terms of order `> k + 1` do not reach `T^m`; `Polynomial.eval₂`/`Polynomial.map` of `MvPolynomial.eval v`).
Source: `06-additive.tex:1147–1176`. -/
theorem dummyFlow_recursion
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) (upper : Bool) (n : ℕ) {q Q : ℂ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc)
      (additiveBChargeAngle0 Pc) upper)
    (hcut : max (128 * (passageMargin (additiveBRoomData S) + 1) ^ 2 + 64)
      (Real.exp (16 * (passageMargin (additiveBRoomData S) + 1) / additiveBChargeAngle0 Pc)) < ‖Q‖)
    {y : AdditiveBBoundedPoint S}
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    {R : ℝ} (hR₁ : ‖Q‖ ≤ 4 * 2 * R) (hR₂ : R ≤ 4 * 2 * ‖Q‖)
    {u : ℂ → ℝ → ℂ} (hu : IsDummyTruncatedFlow T n upper R q Q y u) :
    let M := passageMargin (additiveBRoomData S)
    let ρ := dummyRadius T n Q
    ∀ k : Fin n, ∀ τ ∈ Icc (0 : ℝ) 1,
      cauchyTaylorCoeff ρ (fun P => u P τ) ((k : ℕ) + 1) = cauchyTaylorCoeff ρ (fun P => u P 0) ((k : ℕ) + 1) +
        ∫ t in (0 : ℝ)..τ, additiveBPassagePathDeriv M q y.1 Q t *
          MvPolynomial.eval (fun i : Fin n => cauchyTaylorCoeff ρ (fun P => u P t) ((i : ℕ) + 1))
            (flowRecursion n (driftRecursionCoeff T n upper R q Q (additiveBPassagePath M q y.1 Q t) y (u 0 0)) k) := by
  intro M ρ
  obtain ⟨hdrift, hout, hdriftAn, _, _, _, _, _, _⟩ :=
    dummyFlow_regular P hc' hcc Pc upper n hqQ hcut hy hR₁ hR₂ hu
  have hρ : 0 < ρ := dummyRadius_pos_local T n Q
  have htaylor := dummyFlow_taylor T n upper R q Q y u hu hρ hdrift hout.continuousOn
  have hord : ∀ k : ℕ, 1 ≤ k → ∀ τ ∈ Icc (0 : ℝ) 1,
      cauchyTaylorCoeff ρ (fun P => u P τ) k =
        cauchyTaylorCoeff ρ (fun P => u P 0) k +
          ∫ t in (0 : ℝ)..τ, additiveBPassagePathDeriv M q y.1 Q t *
            cauchyTaylorCoeff ρ (fun P => driftB T n upper ‖q‖ (16 * R) q Q
              (additiveBPassagePath M q y.1 Q t) y P (u P t)) k := by
    have := htaylor
    dsimp only at this
    exact this.2.1
  obtain ⟨_, hana, hrest⟩ := (isDummyTruncatedFlow_iff T n upper R q Q y u).mp hu
  have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * ρ) :=
    Metric.mem_ball_self (by linarith)
  have hd0 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun σ => u 0 σ) 0 (Icc (0 : ℝ) 1) t := by
    intro t ht
    have h := ((hrest 0 h0mem).2 t ht).2
    rw [driftB_at_zero, mul_zero] at h
    exact h
  have hconst : ∀ t ∈ Icc (0 : ℝ) 1, u 0 t = u 0 0 := by
    have hdiff : DifferentiableOn ℝ (fun σ => u 0 σ) (Icc (0 : ℝ) 1) :=
      fun t ht => (hd0 t ht).differentiableWithinAt
    refine constant_of_derivWithin_zero hdiff ?_
    intro x hx
    exact (hd0 x (Ico_subset_Icc_self hx)).derivWithin
      ((uniqueDiffOn_Icc one_pos) x (Ico_subset_Icc_self hx))
  intro k τ hτ
  rw [hord ((k : ℕ) + 1) (by omega) τ hτ]
  refine congrArg (fun z => cauchyTaylorCoeff ρ (fun P => u P 0) ((k : ℕ) + 1) + z) ?_
  refine intervalIntegral.integral_congr ?_
  intro t ht
  have htI : t ∈ Icc (0 : ℝ) τ := by
    rwa [uIcc_of_le hτ.1] at ht
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨htI.1, htI.2.trans hτ.2⟩
  refine congrArg (fun z => additiveBPassagePathDeriv M q y.1 Q t * z) ?_
  have hs : 0 < T.stateRadius := T.stateRadius_positive
  have hgc : ∀ P ∈ Metric.ball (0 : ℂ) (2 * ρ),
      ‖u P t - (S.stateCenter : ℂ)‖ ≤ T.stateRadius / 2 :=
    fun P hP => ((hrest P hP).2 t ht1).1
  have hF0 : ∀ v ∈ Metric.ball (S.stateCenter : ℂ) T.stateRadius,
      driftB T n upper ‖q‖ (16 * R) q Q (additiveBPassagePath M q y.1 Q t) y 0 v = 0 :=
    fun v _ => driftB_at_zero T n upper ‖q‖ (16 * R) q Q
      (additiveBPassagePath M q y.1 Q t) y v
  have hident :=
    cauchyTaylor_comp_eq_flowRecursion hρ hs (hdriftAn t ht1) (hana t ht1) hgc hF0 k
  rw [hident, hconst t ht1]
  unfold driftRecursionCoeff driftChargeCoeff
  rfl

end Hilbert16.AdditiveB
