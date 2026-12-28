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
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.PrimitiveModels
/-! # The charge coefficient of a dummy-charge flow from its endpoint coefficients -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Polynomial
open scoped BigOperators

/-! The dummy radius is a positive ratio of the state room. The factors below are the same formula as
`dummyRadius`, written with the public index sets, so the comparison is definitional. -/

private def endpointMixedMajorant {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) : ℝ :=
  T.stateRadius +
    (∑ m ∈ dummyLeftIndices S K,
      (∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n) * T.fastRadius ^ (∑ i, m i)) +
    (∑ n ∈ dummyRightIndices S K,
      (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n) * T.fastRadius ^ (∑ i, n i)) +
    (∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
      T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i))

private lemma endpointMixedMajorant_pos {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) :
    0 < endpointMixedMajorant T K := by
  unfold endpointMixedMajorant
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

private def endpointDriftMajorant {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) : ℝ :=
  1 + ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
    T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i)

private lemma endpointDriftMajorant_pos {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) :
    0 < endpointDriftMajorant T K := by
  unfold endpointDriftMajorant
  have h : 0 ≤ ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
      T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i) :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ =>
      mul_nonneg (mul_nonneg (T.majorant_nonnegative m n) (pow_nonneg T.fastRadius_positive.le _))
        (pow_nonneg T.fastRadius_positive.le _)
  linarith

private def endpointRadiusExp (S : AdditiveBSpec) (K : ℕ) : ℕ :=
  Nat.ceil (passageMargin (additiveBRoomData S)) * (K + 1) + 1

private def endpointRadiusConst {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) : ℝ :=
  min (1 / 8)
    (min (T.stateRadius / (128 * endpointMixedMajorant T K))
      (T.stateRadius / (576 * endpointDriftMajorant T K))) /
    (2 : ℝ) ^ (endpointRadiusExp S K)

private lemma endpointRadiusConst_pos {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) :
    0 < endpointRadiusConst T K := by
  unfold endpointRadiusConst
  have hm := endpointMixedMajorant_pos T K
  have hd := endpointDriftMajorant_pos T K
  have hs := T.stateRadius_positive
  refine div_pos (lt_min (by norm_num) (lt_min (div_pos hs (by positivity))
    (div_pos hs (by positivity)))) (pow_pos (by norm_num) _)

private def endpointDummyRadius {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (Q : ℂ) : ℝ :=
  endpointRadiusConst T K / (1 + ‖Q‖) ^ (endpointRadiusExp S K)

private lemma endpointDummyRadius_pos {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (Q : ℂ) :
    0 < endpointDummyRadius T K Q := by
  unfold endpointDummyRadius
  exact div_pos (endpointRadiusConst_pos T K) (pow_pos (by linarith [norm_nonneg Q]) _)

set_option maxHeartbeats 2000000 in
private lemma dummyRadius_eq_endpoint {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (Q : ℂ) :
    dummyRadius T K Q = endpointDummyRadius T K Q :=
  rfl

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

/-- Reindex `∑_{i < n} X^{i+1} a_{i+1}` as `∑_{i = 1}^n X^i a_i`. -/
private lemma monomialSum_reindex (n : ℕ) (a : ℕ → ℂ) :
    (∑ i : Fin n, monomial ((i : ℕ) + 1) (a ((i : ℕ) + 1))) =
      ∑ i ∈ Finset.Icc 1 n, monomial i (a i) := by
  refine Finset.sum_bij (fun (i : Fin n) (_ : i ∈ Finset.univ) => (i : ℕ) + 1) ?_ ?_ ?_ ?_
  · intro i _
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact Nat.succ_pos _
    · have hi : (i : ℕ) < n := i.isLt
      omega
  · intro i _ j _ h
    apply Fin.ext
    omega
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hklt : k - 1 < n := by omega
    refine ⟨⟨k - 1, hklt⟩, Finset.mem_univ _, ?_⟩
    exact Nat.sub_add_cancel hk'.1
  · intro i _
    rfl

/-- Evaluating the coefficients of `(flowSeries n) ^ l` substitutes the indeterminates. -/
private lemma eval_flowSeries_coeff (n : ℕ) (v : Fin n → ℂ) (l m : ℕ) :
    MvPolynomial.eval v (((flowSeries n) ^ l).coeff m) =
      ((∑ i : Fin n, monomial ((i : ℕ) + 1) (v i)) ^ l).coeff m := by
  have hbase : (flowSeries n).map (MvPolynomial.eval v) =
      ∑ i : Fin n, monomial ((i : ℕ) + 1) (v i) := by
    unfold flowSeries
    rw [Polynomial.map_sum (MvPolynomial.eval v)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.map_monomial (MvPolynomial.eval v), MvPolynomial.eval_X]
  rw [← Polynomial.coeff_map (MvPolynomial.eval v) m, Polynomial.map_pow (MvPolynomial.eval v) l,
    hbase]

/-- The composition polynomial, evaluated at the coefficients `v`, is the scalar double sum. -/
private lemma eval_compositionSum (n : ℕ) (c : ℕ → ℕ → ℂ) (m : ℕ) (v : Fin n → ℂ)
    (a : ℕ → ℂ) (hv : ∀ i : Fin n, v i = a ((i : ℕ) + 1)) :
    MvPolynomial.eval v (compositionSum n c m) =
      ∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m - j + 1),
        c j l *
          ((∑ i ∈ Finset.Icc 1 n, monomial i (a i)) ^ l).coeff (m - j) := by
  unfold compositionSum
  rw [MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C]
  have hbase : (∑ i : Fin n, monomial ((i : ℕ) + 1) (v i)) =
      ∑ i ∈ Finset.Icc 1 n, monomial i (a i) := by
    refine Eq.trans ?_ (monomialSum_reindex n a)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv i]
  rw [eval_flowSeries_coeff, hbase]

/-- Above the passage cut, the Cauchy charge coefficient of order `n` of a budget-`n` dummy-charge flow is the endpoint coefficient of
order `n` plus a polynomial in the endpoint coefficients of orders `1, …, n`, with the state derivatives at the pure-left state of the
dummy-charge coefficients of the final transformation as coefficients.
Proof sketch (as `dummyFlow_recursion`). `dummyFlow_regular` gives the inputs of `dummyFlow_taylor`; its part (c)
splits the coefficient; `cauchyTaylorCoeff_comp` with `F P v := outerTransformB … P v` (analytic jointly, `dummyFlow_regular` (e)) and
`g := fun P => u P 1` (analytic, within `T.stateRadius / 2` of the centre), `g 0 = u 0 1 = u 0 0` (`dummyFlow_taylor` (a)); match the
polynomial: `MvPolynomial.eval v ((flowSeries n)^l).coeff m = ((∑_{i ∈ Icc 1 n} monomial i (v_i))^l).coeff m` for `m ≤ n`.
Source: `06-additive.tex:1147–1176`. -/
theorem dummyCoeff_endpoint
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
    let ρ := dummyRadius T n Q
    cauchyTaylorCoeff ρ (dummyEndpointValue T n upper R q Q y u) n =
      cauchyTaylorCoeff ρ (fun P => u P 1) n +
        MvPolynomial.eval (fun i : Fin n => cauchyTaylorCoeff ρ (fun P => u P 1) ((i : ℕ) + 1))
          (compositionSum n (stateTaylorCoeff (outerChargeCoeff T n upper R q Q y) (u 0 0)) n) := by
  intro ρ
  have hρ : 0 < ρ := by
    change 0 < dummyRadius T n Q
    rw [dummyRadius_eq_endpoint]
    exact endpointDummyRadius_pos T n Q
  obtain ⟨hdrift, houterAlong, _, _, houterJoint, _⟩ :=
    dummyFlow_regular P hc' hcc Pc upper n hqQ hcut hy hR₁ hR₂ hu
  obtain ⟨-, hana, hrest⟩ := (isDummyTruncatedFlow_iff T n upper R q Q y u).mp hu
  have hzero : ∀ τ ∈ Icc (0 : ℝ) 1, cauchyTaylorCoeff ρ (fun P => u P τ) 0 = u 0 τ :=
    fun τ hτ => cauchyTaylorCoeff_zero_eq_apply hρ (by linarith) (hana τ hτ)
  have htaylor := dummyFlow_taylor T n upper R q Q y u hu hρ hdrift houterAlong.continuousOn
  have hg0 : u 0 1 = u 0 0 := by
    have h := htaylor.1 1 ⟨zero_le_one, le_rfl⟩
    rw [hzero 1 ⟨zero_le_one, le_rfl⟩, hzero 0 ⟨le_rfl, zero_le_one⟩] at h
    exact h
  have hsplit := htaylor.2.2 n
  have hcomp := cauchyTaylorCoeff_comp (s := T.stateRadius) hρ
    (c₀ := (S.stateCenter : ℂ))
    (F := fun P v => outerTransformB T n upper ‖q‖ (16 * R) q Q
      (Hilbert16.AdditiveA.inverseAction (q, y.1, Q)) y P v)
    (g := fun P => u P 1)
    houterJoint
    (hana 1 ⟨zero_le_one, le_rfl⟩)
    (fun z hz => ((hrest z hz).2 1 ⟨zero_le_one, le_rfl⟩).1)
    n
  rw [hsplit, hcomp, hg0]
  rw [eval_compositionSum n (stateTaylorCoeff (outerChargeCoeff T n upper R q Q y) (u 0 0)) n
      (fun i : Fin n => cauchyTaylorCoeff ρ (fun P => u P 1) ((i : ℕ) + 1))
      (fun i => cauchyTaylorCoeff ρ (fun P => u P 1) i) (fun _ => rfl)]
  rfl

end Hilbert16.AdditiveB
