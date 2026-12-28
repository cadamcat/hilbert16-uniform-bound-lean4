import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyEndpoint
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyMirror
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyRecursion
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyRegular
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyTaylor
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.MonomialFlow
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.NilpotentTransfer
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.TransferDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.PrimitiveModels
/-! # The charge coefficient of a dummy-charge flow through a fundamental matrix -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators Matrix

/-! The dummy radius is a quotient of positive room constants. Its factors are private at the
definition, so the same formula is repeated and identified by definitional equality. -/

private def transferMixedMajorant {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) : ℝ :=
  T.stateRadius +
    (∑ m ∈ dummyLeftIndices S K,
      (∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n) * T.fastRadius ^ (∑ i, m i)) +
    (∑ n ∈ dummyRightIndices S K,
      (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n) * T.fastRadius ^ (∑ i, n i)) +
    (∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
      T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i))

private lemma transferMixedMajorant_pos {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) :
    0 < transferMixedMajorant T K := by
  unfold transferMixedMajorant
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

private def transferDriftMajorant {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) : ℝ :=
  1 + ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
    T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i)

private lemma transferDriftMajorant_pos {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) :
    0 < transferDriftMajorant T K := by
  unfold transferDriftMajorant
  have h : 0 ≤ ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
      T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i) :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ =>
      mul_nonneg (mul_nonneg (T.majorant_nonnegative m n) (pow_nonneg T.fastRadius_positive.le _))
        (pow_nonneg T.fastRadius_positive.le _)
  linarith

private def transferPowerBound (S : AdditiveBSpec) : ℕ :=
  Nat.ceil (passageMargin (additiveBRoomData S))

private def transferRadiusExp (S : AdditiveBSpec) (K : ℕ) : ℕ :=
  transferPowerBound S * (K + 1) + 1

private def transferRadiusConst {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) : ℝ :=
  min (1 / 8)
    (min (T.stateRadius / (128 * transferMixedMajorant T K))
      (T.stateRadius / (576 * transferDriftMajorant T K))) /
    (2 : ℝ) ^ (transferRadiusExp S K)

private lemma transferRadiusConst_pos {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) :
    0 < transferRadiusConst T K := by
  unfold transferRadiusConst
  have hm := transferMixedMajorant_pos T K
  have hd := transferDriftMajorant_pos T K
  have hs := T.stateRadius_positive
  refine div_pos (lt_min (by norm_num) (lt_min (div_pos hs (by positivity))
    (div_pos hs (by positivity)))) (pow_pos (by norm_num) _)

private def transferRadius {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (Q : ℂ) : ℝ :=
  transferRadiusConst T K / (1 + ‖Q‖) ^ (transferRadiusExp S K)

private lemma transferRadius_pos {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (Q : ℂ) :
    0 < transferRadius T K Q := by
  unfold transferRadius
  exact div_pos (transferRadiusConst_pos T K) (pow_pos (by linarith [norm_nonneg Q]) _)

set_option maxHeartbeats 8000000 in
private lemma dummyRadius_eq_transfer {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (Q : ℂ) :
    dummyRadius T K Q = transferRadius T K Q :=
  rfl

private lemma indexWeight_add {n : ℕ} (α β : Fin n →₀ ℕ) :
    indexWeight (α + β) = indexWeight α + indexWeight β := by
  simp only [indexWeight, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

private lemma indexWeight_single {n : ℕ} (i : Fin n) :
    indexWeight (Finsupp.single i 1) = (i : ℕ) + 1 := by
  unfold indexWeight
  rw [Finset.sum_eq_single i]
  · simp [Finsupp.single_eq_same]
  · intro j _ hj
    simp [Finsupp.single_eq_of_ne hj]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private lemma indexWeight_zero {n : ℕ} : indexWeight (0 : Fin n →₀ ℕ) = 0 := by
  simp [indexWeight]

private lemma le_indexWeight {n : ℕ} (β : Fin n →₀ ℕ) (i : Fin n) : β i ≤ indexWeight β := by
  unfold indexWeight
  have hmul : β i ≤ ((i : ℕ) + 1) * β i := by
    simpa [one_mul] using Nat.mul_le_mul_right (β i) (Nat.le_add_left 1 (i : ℕ))
  refine hmul.trans ?_
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun j : Fin n => ((j : ℕ) + 1) * β j) (Finset.mem_univ i)]
  exact Nat.le_add_right _ _

private lemma mem_weightedIndices_of_le {n : ℕ} {α : Fin n →₀ ℕ}
    (hw : indexWeight α ≤ n) : α ∈ weightedIndices n := by
  have hbound : ∀ i, α i ≤ n := fun i => (le_indexWeight α i).trans hw
  rw [weightedIndices, Finset.mem_filter]
  refine ⟨?_, hw⟩
  rw [Finset.mem_image]
  refine ⟨fun i => α i, ?_, ?_⟩
  · rw [Finset.mem_image]
    refine ⟨fun i => ⟨α i, Nat.lt_succ_of_le (hbound i)⟩, Finset.mem_univ _, rfl⟩
  · ext i
    rw [Finsupp.coe_equivFunOnFinite_symm]

/-- A polynomial in `T` whose coefficient of `T^m` is weighted-homogeneous of weight `m`. -/
private def hasWeight (n : ℕ) (p : Polynomial (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ m β, (p.coeff m).coeff β ≠ 0 → indexWeight β = m

private lemma hasWeight_one (n : ℕ) : hasWeight n (1 : Polynomial (MvPolynomial (Fin n) ℂ)) := by
  intro m β hβ
  classical
  rw [Polynomial.coeff_one] at hβ
  split_ifs at hβ with hm
  · subst hm
    rw [MvPolynomial.coeff_one] at hβ
    split_ifs at hβ with h0
    · rw [← h0]
      exact indexWeight_zero
    · exact (hβ rfl).elim
  · exact (hβ (by simp)).elim

private lemma hasWeight_mul {n : ℕ} {p q : Polynomial (MvPolynomial (Fin n) ℂ)}
    (hp : hasWeight n p) (hq : hasWeight n q) : hasWeight n (p * q) := by
  intro m β hβ
  classical
  rw [Polynomial.coeff_mul] at hβ
  rw [MvPolynomial.coeff_sum] at hβ
  obtain ⟨⟨a, b⟩, hab, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  rw [MvPolynomial.coeff_mul] at hterm
  obtain ⟨⟨γ, δ⟩, hγδ, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero hterm
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hγδ
  have hγ : (p.coeff a).coeff γ ≠ 0 := by
    intro h
    exact hmul (by rw [h, zero_mul])
  have hδ : (q.coeff b).coeff δ ≠ 0 := by
    intro h
    exact hmul (by rw [h, mul_zero])
  rw [← hγδ, indexWeight_add, hp a γ hγ, hq b δ hδ]
  exact hab

private lemma hasWeight_pow {n : ℕ} (p : Polynomial (MvPolynomial (Fin n) ℂ))
    (hp : hasWeight n p) (l : ℕ) : hasWeight n (p ^ l) := by
  induction l with
  | zero => simpa using hasWeight_one n
  | succ l ih =>
    rw [pow_succ]
    exact hasWeight_mul ih hp

private lemma flowSeries_hasWeight (n : ℕ) : hasWeight n (flowSeries n) := by
  intro m β hβ
  classical
  unfold flowSeries at hβ
  rw [Polynomial.finsetSum_coeff] at hβ
  rw [MvPolynomial.coeff_sum] at hβ
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  rw [Polynomial.coeff_monomial] at hi
  split_ifs at hi with hdeg
  · rw [MvPolynomial.coeff_X] at hi
    split_ifs at hi with hsingle
    · rw [← hsingle, indexWeight_single]
      exact hdeg
    · exact (hi rfl).elim
  · exact (hi (by simp)).elim

private lemma flowRecursion_coeff_eq {n : ℕ} (c : ℕ → ℕ → ℂ) (k : Fin n) (β : Fin n →₀ ℕ) :
    (flowRecursion n c k).coeff β =
      ∑ j ∈ Finset.Icc 1 ((k : ℕ) + 1), ∑ l ∈ Finset.range ((k : ℕ) + 2 - j),
        c j l * (((flowSeries n) ^ l).coeff ((k : ℕ) + 1 - j)).coeff β := by
  unfold flowRecursion
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [MvPolynomial.coeff_C_mul]

/-- Every monomial of `flowRecursion` has weight strictly less than the order of the differentiated coefficient. -/
private lemma flowRecursion_coeff_weight {n : ℕ} (c : ℕ → ℕ → ℂ) (k : Fin n) {β : Fin n →₀ ℕ}
    (hβ : (flowRecursion n c k).coeff β ≠ 0) : indexWeight β < (k : ℕ) + 1 := by
  classical
  rw [flowRecursion_coeff_eq] at hβ
  obtain ⟨j, hj, hjβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  obtain ⟨l, -, hlβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hjβ
  have hcoeff : (((flowSeries n) ^ l).coeff ((k : ℕ) + 1 - j)).coeff β ≠ 0 := by
    intro h
    exact hlβ (by rw [h, mul_zero])
  have hw := hasWeight_pow (flowSeries n) (flowSeries_hasWeight n) l ((k : ℕ) + 1 - j) β hcoeff
  rw [hw]
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  exact Nat.sub_lt (Nat.succ_pos _) (Nat.one_pos.trans_le hj1)

private lemma monomialFlowMatrix_weight_lt {n : ℕ} {F : Fin n → MvPolynomial (Fin n) ℂ}
    (hFw : ∀ k β, (F k).coeff β ≠ 0 → indexWeight β < (k : ℕ) + 1) {α β : Fin n →₀ ℕ}
    (hβ : monomialFlowMatrix F α β ≠ 0) : indexWeight β < indexWeight α := by
  classical
  unfold monomialFlowMatrix at hβ
  rw [MvPolynomial.coeff_sum] at hβ
  obtain ⟨k, -, hcoeff⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  rw [MvPolynomial.coeff_mul] at hcoeff
  obtain ⟨⟨γ, δ⟩, hγδ, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hγδ
  have hsum : γ + δ = β := hγδ
  have hγ : (MvPolynomial.pderiv k (MvPolynomial.monomial α (1 : ℂ))).coeff γ ≠ 0 := by
    intro h
    exact hmul (by rw [h, zero_mul])
  have hδ : (F k).coeff δ ≠ 0 := by
    intro h
    exact hmul (by rw [h, mul_zero])
  rw [MvPolynomial.coeff_pderiv] at hγ
  have hmon : (MvPolynomial.monomial α (1 : ℂ)).coeff (γ + Finsupp.single k 1) ≠ 0 := by
    intro h
    exact hγ (by rw [h, zero_mul])
  have hEq : α = γ + Finsupp.single k 1 := by
    rw [MvPolynomial.coeff_monomial] at hmon
    split_ifs at hmon with hEq
    · exact hEq
    · exact (hmon rfl).elim
  rw [← hsum, hEq, indexWeight_add, indexWeight_add, indexWeight_single]
  exact Nat.add_lt_add_left (hFw k δ hδ) (indexWeight γ)

private lemma compositionSum_coeff_weight {n m : ℕ} (c : ℕ → ℕ → ℂ) {β : Fin n →₀ ℕ}
    (hβ : (compositionSum n c m).coeff β ≠ 0) : indexWeight β ≤ m := by
  classical
  unfold compositionSum at hβ
  rw [MvPolynomial.coeff_sum] at hβ
  obtain ⟨j, hj, hjβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  rw [MvPolynomial.coeff_sum] at hjβ
  obtain ⟨l, -, hlβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hjβ
  rw [MvPolynomial.coeff_C_mul] at hlβ
  have hcoeff : (((flowSeries n) ^ l).coeff (m - j)).coeff β ≠ 0 := by
    intro h
    exact hlβ (by rw [h, mul_zero])
  have hw := hasWeight_pow (flowSeries n) (flowSeries_hasWeight n) l (m - j) β hcoeff
  rw [hw]
  exact Nat.sub_le _ _

private lemma endpointPolynomial_coeff_weight {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (n : ℕ) (upper : Bool) (R : ℝ) (q Q : ℂ)
    (y : AdditiveBBoundedPoint S) (H : ℂ) {β : Fin n →₀ ℕ}
    (hβ : (endpointPolynomial T n upper R q Q y H).coeff β ≠ 0) : indexWeight β ≤ n := by
  classical
  unfold endpointPolynomial at hβ
  by_cases hn : 0 < n
  · -- Keep the head as a variable so its coefficient matches the sum by name.
    generalize hhead :
      (if h : 0 < n then MvPolynomial.X (⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ : Fin n)
        else MvPolynomial.C H) = head at hβ
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hβ
    by_cases hX : head.coeff β = 0
    · have hcomp :
          (compositionSum n (stateTaylorCoeff (outerChargeCoeff T n upper R q Q y) H) n).coeff β ≠
            0 := by
        intro h
        exact hβ (by rw [hX, h, zero_add])
      exact compositionSum_coeff_weight _ hcomp
    · let i : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      have hXpoly : head = MvPolynomial.X i := by
        rw [← hhead, dif_pos hn]
      rw [hXpoly, MvPolynomial.coeff_X] at hX
      split_ifs at hX with hs
      · rw [← hs, indexWeight_single]
        have hcoe : (i : ℕ) = n - 1 := rfl
        have hval : (i : ℕ) + 1 = n := by rw [hcoe]; omega
        exact le_of_eq hval
      · exact (hX rfl).elim
  · have hhead :
        (if h : 0 < n then MvPolynomial.X (⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ : Fin n)
          else MvPolynomial.C H) = MvPolynomial.C H := by
      rw [dif_neg hn]
    rw [hhead, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hβ
    by_cases hC : (MvPolynomial.C H).coeff β = 0
    · have hcomp :
          (compositionSum n (stateTaylorCoeff (outerChargeCoeff T n upper R q Q y) H) n).coeff β ≠
            0 := by
        intro h
        exact hβ (by rw [hC, h, zero_add])
      exact compositionSum_coeff_weight _ hcomp
    · rw [MvPolynomial.coeff_C] at hC
      split_ifs at hC with h0
      · rw [← h0, indexWeight_zero]
        exact Nat.zero_le n
      · exact (hC rfl).elim

private lemma eval_eq_weightedSum {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (hP : ∀ β, P.coeff β ≠ 0 → β ∈ weightedIndices n) (x : Fin n → ℂ) :
    MvPolynomial.eval x P =
      ∑ β ∈ weightedIndices n,
        P.coeff β * MvPolynomial.eval x (MvPolynomial.monomial β (1 : ℂ)) := by
  rw [MvPolynomial.eval_eq]
  have hsupp : P.support ⊆ weightedIndices n := fun β hβ => hP β (MvPolynomial.mem_support_iff.mp hβ)
  have hrewrite :
      ∑ d ∈ P.support, P.coeff d * ∏ i ∈ d.support, x i ^ d i =
        ∑ d ∈ P.support, P.coeff d * MvPolynomial.eval x (MvPolynomial.monomial d (1 : ℂ)) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
  rw [hrewrite]
  exact Finset.sum_subset hsupp fun β _ hnot => by
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]

private lemma mulVec_monomialMatrix {n : ℕ} (F : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ)
    (α : weightedIndices n) :
    ((fun β γ : weightedIndices n => monomialFlowMatrix F β.1 γ.1) *ᵥ coeffMonomials n x) α =
      ∑ β ∈ weightedIndices n,
        monomialFlowMatrix F α.1 β *
          MvPolynomial.eval x (MvPolynomial.monomial β (1 : ℂ)) := by
  let A : Matrix (weightedIndices n) (weightedIndices n) ℂ :=
    fun β γ => monomialFlowMatrix F β.1 γ.1
  change (A *ᵥ coeffMonomials n x) α = _
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [A, coeffMonomials]
  exact Finset.sum_coe_sort
    (f := fun β => monomialFlowMatrix F α.1 β *
      MvPolynomial.eval x (MvPolynomial.monomial β (1 : ℂ)))
    (s := weightedIndices n)

private lemma continuousOn_flowRecursion_coeff {n : ℕ} {c : ℂ → ℕ → ℕ → ℂ} {U : Set ℂ}
    (hc : ∀ j l, ContinuousOn (fun p => c p j l) U) (k : Fin n) (β : Fin n →₀ ℕ) :
    ContinuousOn (fun p => (flowRecursion n (c p) k).coeff β) U := by
  refine (continuousOn_finsetSum (Finset.Icc 1 ((k : ℕ) + 1)) fun j _ =>
    continuousOn_finsetSum (Finset.range ((k : ℕ) + 2 - j)) fun l _ =>
      (hc j l).mul_const ((((flowSeries n) ^ l).coeff ((k : ℕ) + 1 - j)).coeff β)).congr ?_
  intro p _
  exact flowRecursion_coeff_eq (c p) k β

private lemma continuousOn_monomialFlow_of_recursion {n : ℕ} {c : ℂ → ℕ → ℕ → ℂ} {U : Set ℂ}
    (hc : ∀ j l, ContinuousOn (fun p => c p j l) U) (α β : Fin n →₀ ℕ) :
    ContinuousOn (fun p => monomialFlowMatrix (fun k => flowRecursion n (c p) k) α β) U := by
  classical
  refine (continuousOn_finsetSum Finset.univ fun k _ =>
    continuousOn_finsetSum (Finset.HasAntidiagonal.antidiagonal β) fun γδ _ =>
      (continuousOn_flowRecursion_coeff hc k γδ.2).const_mul
        ((MvPolynomial.pderiv k (MvPolynomial.monomial α (1 : ℂ))).coeff γδ.1)).congr ?_
  intro p _
  unfold monomialFlowMatrix
  dsimp
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.coeff_mul]

private lemma continuousOn_coeffMonomials {n : ℕ} {v : ℝ → Fin n → ℂ}
    (hv : ∀ k, ContinuousOn (fun t => v t k) (Icc (0 : ℝ) 1)) (α : Fin n →₀ ℕ) :
    ContinuousOn (fun t => MvPolynomial.eval (v t) (MvPolynomial.monomial α (1 : ℂ)))
      (Icc (0 : ℝ) 1) := by
  refine (continuousOn_finsetProd (Finset.univ : Finset (Fin n))
    fun i _ => (hv i).pow (α i)).congr ?_
  intro t _
  dsimp
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

/-- The Cauchy coefficient of order `0` is the value at the centre. -/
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

/-- Cauchy coefficients of a jointly continuous family are continuous in the parameter. -/
private lemma continuousOn_cauchyTaylor_param {ρ : ℝ} (hρ : 0 < ρ) {u : ℂ → ℝ → ℂ}
    (hu : ContinuousOn (fun wt : ℂ × ℝ => u wt.1 wt.2)
      (Metric.ball (0 : ℂ) (2 * ρ) ×ˢ Icc (0 : ℝ) 1)) (j : ℕ) :
    ContinuousOn (fun t => cauchyTaylorCoeff ρ (fun P => u P t) j) (Icc (0 : ℝ) 1) := by
  let clamp : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hclamp_mem : ∀ t, clamp t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_eq : ∀ t ∈ Icc (0 : ℝ) 1, clamp t = t := by
    intro t ht
    simp only [clamp]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hsphere : ∀ θ, circleMap (0 : ℂ) ρ θ ∈ Metric.ball (0 : ℂ) (2 * ρ) := by
    intro θ
    have hmem := circleMap_mem_sphere (0 : ℂ) hρ.le θ
    rw [Metric.mem_sphere, dist_zero_right] at hmem
    rw [Metric.mem_ball, dist_zero_right, hmem]
    linarith
  let integrand : ℝ → ℝ → ℂ := fun t θ =>
    deriv (circleMap (0 : ℂ) ρ) θ •
      ((circleMap (0 : ℂ) ρ θ)⁻¹ ^ (j + 1) * u (circleMap (0 : ℂ) ρ θ) (clamp t))
  have huncurry : Continuous (fun p : ℝ × ℝ => integrand p.1 p.2) := by
    have hmap : Continuous (circleMap (0 : ℂ) ρ) := continuous_circleMap 0 ρ
    have hderiv_cont : Continuous (fun θ : ℝ => deriv (circleMap (0 : ℂ) ρ) θ) := by
      have hmul : Continuous (circleMap (0 : ℂ) ρ * fun _ : ℝ => (Complex.I : ℂ)) :=
        hmap.mul continuous_const
      have heq : (fun θ : ℝ => deriv (circleMap (0 : ℂ) ρ) θ) =
          circleMap (0 : ℂ) ρ * fun _ : ℝ => (Complex.I : ℂ) := by
        ext θ
        simp [deriv_circleMap, Pi.mul_apply]
      rw [heq]
      exact hmul
    have hinv : Continuous (fun θ : ℝ => (circleMap (0 : ℂ) ρ θ)⁻¹) :=
      Continuous.inv₀ hmap fun θ => circleMap_ne_center hρ.ne'
    have hker : Continuous (fun θ : ℝ =>
        deriv (circleMap (0 : ℂ) ρ) θ • (circleMap (0 : ℂ) ρ θ)⁻¹ ^ (j + 1)) :=
      hderiv_cont.smul (hinv.pow (j + 1))
    have hφ : Continuous (fun p : ℝ × ℝ => (circleMap (0 : ℂ) ρ p.2, clamp p.1)) :=
      (hmap.comp continuous_snd).prodMk (hclamp_cont.comp continuous_fst)
    have huφ : Continuous (fun p : ℝ × ℝ => u (circleMap (0 : ℂ) ρ p.2) (clamp p.1)) :=
      hu.comp_continuous hφ fun p => ⟨hsphere p.2, hclamp_mem p.1⟩
    have hrewrite : (fun p : ℝ × ℝ => integrand p.1 p.2) =
        fun p => (deriv (circleMap (0 : ℂ) ρ) p.2 • (circleMap (0 : ℂ) ρ p.2)⁻¹ ^ (j + 1)) *
          u (circleMap (0 : ℂ) ρ p.2) (clamp p.1) := by
      ext p
      simp only [integrand, smul_eq_mul, mul_assoc]
    rw [hrewrite]
    exact (hker.comp continuous_snd).mul huφ
  have hint : Continuous (fun t => ∫ θ in (0 : ℝ)..2 * Real.pi, integrand t θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := integrand) (μ := MeasureTheory.volume) huncurry 0 (2 * Real.pi)
  have hcircle : ∀ t ∈ Icc (0 : ℝ) 1,
      circleIntegral (fun w => w⁻¹ ^ (j + 1) * u w t) 0 ρ =
        ∫ θ in (0 : ℝ)..2 * Real.pi, integrand t θ := by
    intro t ht
    rw [circleIntegral]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [integrand, hclamp_eq t ht]
  have hscaled : Continuous (fun t => (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, integrand t θ) := by
    have hconst : Continuous fun _ : ℝ => (2 * Real.pi * Complex.I : ℂ)⁻¹ := continuous_const
    have hmul := hconst.mul hint
    have heq : (fun t => (2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi, integrand t θ) =
        (fun _ : ℝ => (2 * Real.pi * Complex.I : ℂ)⁻¹) *
          fun t => ∫ θ in (0 : ℝ)..2 * Real.pi, integrand t θ := by
      ext t
      simp [Pi.mul_apply]
    rw [heq]
    exact hmul
  refine hscaled.continuousOn.congr ?_
  intro t ht
  unfold cauchyTaylorCoeff
  dsimp
  exact congrArg (fun z => (2 * Real.pi * Complex.I : ℂ)⁻¹ * z) (hcircle t ht)

/-- Above the passage cut, for every fundamental matrix `Y` of the weight-lowering monomial system that is holomorphic on an open set
containing the passage path, the charge coefficient of order `n` is the endpoint functional applied to `Y (W) Y (q)⁻¹` times the initial
monomials.
Proof sketch. `dummyFlow_regular` (f): the path runs from `q` to `W := inverseAction (q, y.1, Q)` with continuous
derivative `γ'`. `dummyFlow_recursion` is the hypothesis `hrec` of `monomialFlow_integral` with `a := γ'`, `v t i := cauchyTaylorCoeff ρ
(fun P => u P t) (i + 1)` (continuous in `t`: the circle integral of the jointly continuous flow, `isDummyTruncatedFlow_iff`) and
`F t k := flowRecursion n (driftRecursionCoeff … (γ t) … (u 0 0)) k` (coefficients continuous in `t` by `hDc` and the path; weight `≤ k`:
`((flowSeries n)^l).coeff m` is a sum of monomials of weight `m` and `m = k + 1 - j ≤ k`). Its matrix is `transferMatrix … (γ t)`, so
`nilpotentTransfer_eq` (weight `indexWeight`, `N := transferMatrix …`, continuous on `U` from `hDc`) gives `M (1) = Y (W) Y (q)⁻¹ M (0)`. Finally
`dummyCoeff_endpoint`: the coefficient is `MvPolynomial.eval (v 1) (endpointPolynomial …)` (for `n = 0` the constant `u 0 0 = u 0 1`,
`dummyFlow_taylor` (a)), and every monomial of `endpointPolynomial` has weight `≤ n`, so it is `∑_α coeff_α · M_α (1)` over `weightedIndices n`.
Source: `06-additive.tex:1162–1176`. -/
theorem dummyCoeff_transfer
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
    {u : ℂ → ℝ → ℂ} (hu : IsDummyTruncatedFlow T n upper R q Q y u)
    {U : Set ℂ} (hU : IsOpen U)
    (hγU : ∀ t ∈ Icc (0 : ℝ) 1, additiveBPassagePath (passageMargin (additiveBRoomData S)) q y.1 Q t ∈ U)
    (hDc : ∀ j l, ContinuousOn (fun p => driftRecursionCoeff T n upper R q Q p y (u 0 0) j l) U)
    {Y : ℂ → Matrix (weightedIndices n) (weightedIndices n) ℂ}
    (hY : ∀ p ∈ U, ∀ α β, HasDerivAt (fun p => Y p α β) ((transferMatrix T n upper R q Q p y (u 0 0) * Y p) α β) p)
    (hYq : IsUnit (Y q).det) :
    let ρ := dummyRadius T n Q
    cauchyTaylorCoeff ρ (dummyEndpointValue T n upper R q Q y u) n =
      ∑ α, (endpointPolynomial T n upper R q Q y (u 0 0)).coeff α.1 *
        (Y (Hilbert16.AdditiveA.inverseAction (q, y.1, Q)) *ᵥ ((Y q)⁻¹ *ᵥ
          coeffMonomials n (fun i => cauchyTaylorCoeff ρ (fun P => u P 0) ((i : ℕ) + 1)))) α := by
  intro ρ
  classical
  have hρ : 0 < ρ := by
    change 0 < dummyRadius T n Q
    rw [dummyRadius_eq_transfer]
    exact transferRadius_pos T n Q
  obtain ⟨hdrift, houter, _, _, _, hpath0, hpath1, hderivCont, hderiv⟩ :=
    dummyFlow_regular P hc' hcc Pc upper n hqQ hcut hy hR₁ hR₂ hu
  obtain ⟨hjoint, hana, _⟩ := (isDummyTruncatedFlow_iff T n upper R q Q y u).mp hu
  let γ : ℝ → ℂ := additiveBPassagePath (passageMargin (additiveBRoomData S)) q y.1 Q
  let a : ℝ → ℂ := additiveBPassagePathDeriv (passageMargin (additiveBRoomData S)) q y.1 Q
  let v : ℝ → Fin n → ℂ := fun t i =>
    cauchyTaylorCoeff ρ (fun P => u P t) ((i : ℕ) + 1)
  let coeffAt : ℂ → ℕ → ℕ → ℂ := fun p j l =>
    driftRecursionCoeff T n upper R q Q p y (u 0 0) j l
  let F : ℝ → Fin n → MvPolynomial (Fin n) ℂ := fun t k => flowRecursion n (coeffAt (γ t)) k
  let N : ℂ → Matrix (weightedIndices n) (weightedIndices n) ℂ :=
    fun p => transferMatrix T n upper R q Q p y (u 0 0)
  let M : ℝ → weightedIndices n → ℂ := fun t => coeffMonomials n (v t)
  have hγ0 : γ 0 = q := by simpa [γ] using hpath0
  have hγ1 : γ 1 = Hilbert16.AdditiveA.inverseAction (q, y.1, Q) := by simpa [γ] using hpath1
  have ha : ContinuousOn a (Icc (0 : ℝ) 1) := by simpa [a] using hderivCont
  have hγd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (a t) (Icc 0 1) t := by
    intro t ht
    simpa [γ, a] using hderiv t ht
  have hγmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := by
    intro t ht
    simpa [γ] using hγU t ht
  have hγc : ContinuousOn γ (Icc (0 : ℝ) 1) := fun t ht => (hγd t ht).continuousWithinAt
  have hv : ∀ k, ContinuousOn (fun t => v t k) (Icc (0 : ℝ) 1) := by
    intro k
    simpa [v] using continuousOn_cauchyTaylor_param hρ hjoint ((k : ℕ) + 1)
  have hc : ∀ j l, ContinuousOn (fun p => coeffAt p j l) U := by
    intro j l
    simpa [coeffAt] using hDc j l
  have hrecursion := dummyFlow_recursion P hc' hcc Pc upper n hqQ hcut hy hR₁ hR₂ hu
  dsimp only at hrecursion
  have hrec : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1,
      v τ k = v 0 k + ∫ t in (0 : ℝ)..τ, a t * MvPolynomial.eval (v t) (F t k) := by
    intro k τ hτ
    simpa [v, a, F, γ, coeffAt] using hrecursion k τ hτ
  have hFc : ∀ k β, ContinuousOn (fun t => (F t k).coeff β) (Icc (0 : ℝ) 1) := by
    intro k β
    simpa [F, coeffAt, γ] using
      (continuousOn_flowRecursion_coeff (c := coeffAt) (U := U) hc k β).comp' hγc hγmem
  have hFw : ∀ t k β, (F t k).coeff β ≠ 0 → indexWeight β < (k : ℕ) + 1 := by
    intro t k β hβ
    simpa [F, coeffAt] using flowRecursion_coeff_weight (coeffAt (γ t)) k hβ
  have hflow := monomialFlow_integral (a := a) (v := v) (F := F) ha hv hFc hFw hrec
  obtain ⟨-, hint⟩ := hflow
  have hMint : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i,
      M τ i = M 0 i + ∫ t in (0 : ℝ)..τ, a t * (N (γ t) *ᵥ M t) i := by
    intro τ hτ i
    have hmono := hint i.1 i.2 τ hτ
    unfold M coeffMonomials
    rw [hmono]
    refine congrArg (fun z => MvPolynomial.eval (v 0) (MvPolynomial.monomial i.1 (1 : ℂ)) + z) ?_
    refine intervalIntegral.integral_congr fun t _ => ?_
    refine congrArg (fun z => a t * z) ?_
    unfold N transferMatrix
    exact (mulVec_monomialMatrix
      (fun k => flowRecursion n (driftRecursionCoeff T n upper R q Q (γ t) y (u 0 0)) k)
      (v t) i).symm
  have hN : ∀ p ∈ U, ∀ i j, N p i j ≠ 0 → indexWeight j.1 < indexWeight i.1 := by
    intro p _ i j hne
    have hβ : monomialFlowMatrix (fun k => flowRecursion n (coeffAt p) k) i.1 j.1 ≠ 0 := by
      simpa [N, transferMatrix, coeffAt] using hne
    exact monomialFlowMatrix_weight_lt
      (fun k β hβ' => flowRecursion_coeff_weight (coeffAt p) k hβ') hβ
  have hNc : ∀ i j, ContinuousOn (fun p => N p i j) U := by
    intro i j
    simpa [N, transferMatrix, coeffAt] using
      continuousOn_monomialFlow_of_recursion (c := coeffAt) hc i.1 j.1
  have hMc : ∀ i, ContinuousOn (fun t => M t i) (Icc (0 : ℝ) 1) := by
    intro i
    simpa [M, coeffMonomials] using continuousOn_coeffMonomials hv i.1
  have hYN : ∀ p ∈ U, ∀ i j,
      HasDerivAt (fun p => Y p i j) ((N p * Y p) i j) p := by
    intro p hp i j
    simpa [N] using hY p hp i j
  have hY0 : IsUnit (Y (γ 0)).det := by simpa [hγ0] using hYq
  have hsol := nilpotentTransfer_eq (fun i : weightedIndices n => indexWeight i.1)
    hU hN hNc hγmem hγd ha hMc hMint hYN hY0
  simp only [hγ0, hγ1] at hsol
  have hzero_at : ∀ τ ∈ Icc (0 : ℝ) 1,
      cauchyTaylorCoeff ρ (fun P => u P τ) 0 = u 0 τ := by
    intro τ hτ
    exact cauchyTaylorCoeff_zero_eq_apply hρ (by linarith) (hana τ hτ)
  have htaylor := dummyFlow_taylor T n upper R q Q y u hu hρ hdrift houter.continuousOn
  dsimp only at htaylor
  have hconst : u 0 1 = u 0 0 := by
    have h := htaylor.1 1 ⟨zero_le_one, le_rfl⟩
    rw [hzero_at 1 ⟨zero_le_one, le_rfl⟩, hzero_at 0 ⟨le_rfl, zero_le_one⟩] at h
    exact h
  have hendpoint :
      cauchyTaylorCoeff ρ (dummyEndpointValue T n upper R q Q y u) n =
        MvPolynomial.eval (v 1)
          (endpointPolynomial T n upper R q Q y (u 0 0)) := by
    have hend := dummyCoeff_endpoint P hc' hcc Pc upper n hqQ hcut hy hR₁ hR₂ hu
    dsimp only at hend
    rw [hend]
    unfold endpointPolynomial
    rw [MvPolynomial.eval_add]
    have hv1 : (fun i : Fin n => cauchyTaylorCoeff ρ (fun P => u P 1) ((i : ℕ) + 1)) = v 1 := by
      funext i
      simp [v]
    rw [hv1]
    refine congrArg (fun z => z + MvPolynomial.eval (v 1)
      (compositionSum n (stateTaylorCoeff (outerChargeCoeff T n upper R q Q y) (u 0 0)) n)) ?_
    by_cases hn : 0 < n
    · rw [dif_pos hn, MvPolynomial.eval_X]
      unfold v
      have hcoe : ((⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) : ℕ) = n - 1 := rfl
      have hidx : ((⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) : ℕ) + 1 = n := by
        rw [hcoe]; omega
      rw [hidx]
    · rw [dif_neg hn, MvPolynomial.eval_C]
      have hn0 : n = 0 := by omega
      subst hn0
      rw [hzero_at 1 ⟨zero_le_one, le_rfl⟩]
      exact hconst
  rw [hendpoint]
  rw [eval_eq_weightedSum (endpointPolynomial T n upper R q Q y (u 0 0))
    (fun β hβ => mem_weightedIndices_of_le
      (endpointPolynomial_coeff_weight T n upper R q Q y (u 0 0) hβ))
    (v 1)]
  rw [(Finset.sum_coe_sort
    (f := fun β => (endpointPolynomial T n upper R q Q y (u 0 0)).coeff β *
      MvPolynomial.eval (v 1) (MvPolynomial.monomial β (1 : ℂ)))
    (s := weightedIndices n)).symm]
  have hEval : ∀ α : weightedIndices n,
      MvPolynomial.eval (v 1) (MvPolynomial.monomial (α : Fin n →₀ ℕ) (1 : ℂ)) = M 1 α := by
    intro α
    unfold M coeffMonomials
    rfl
  have hM0 : M 0 =
      coeffMonomials n (fun i => cauchyTaylorCoeff ρ (fun P => u P 0) ((i : ℕ) + 1)) := by
    unfold M v
    rfl
  simp only [hEval, hsol, hM0]

end Hilbert16.AdditiveB
