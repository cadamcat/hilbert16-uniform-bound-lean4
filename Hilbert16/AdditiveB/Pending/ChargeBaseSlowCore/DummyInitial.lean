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
/-! # The initial dummy-charge coefficients of a dummy-charge flow -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators
open Polynomial Metric

/-- A positive power of the monomial `X ^ N` does not contribute to coefficients of degree less than `N`. -/
private lemma coeff_pow_add_high {l N m : ℕ} (p q : ℂ[X]) (hm : m < N) :
    ((p + X ^ N * q) ^ l).coeff m = (p ^ l).coeff m := by
  rw [add_comm, add_pow, finsetSum_coeff]
  refine (Finset.sum_eq_single (0 : ℕ) ?_ ?_).trans ?_
  · intro i hi hine
    have hi1 : 1 ≤ i := by
      have hi' : i < l + 1 := Finset.mem_range.mp hi
      omega
    have hnot : ¬ N * i ≤ m := by
      have hNi : N ≤ N * i := by simpa using Nat.mul_le_mul_left N hi1
      omega
    rw [mul_pow, ← pow_mul, mul_assoc, mul_assoc, coeff_X_pow_mul', ite_eq_right hnot]
  · intro h0
    exact (h0 (Finset.mem_range.mpr (Nat.succ_pos l))).elim
  · simp [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]

/-- Reindex the weighted monomials `∑_{i < n} a_{i+1} X^{i+1}` as a sum over degrees `1, …, n`. -/
private lemma sum_monomial_fin_eq_Icc {n : ℕ} (a : ℕ → ℂ) :
    ∑ i : Fin n, monomial ((i : ℕ) + 1) (a ((i : ℕ) + 1)) =
      ∑ j ∈ Finset.Icc 1 n, monomial j (a j) := by
  refine Finset.sum_bij (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => (i : ℕ) + 1) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt i.isLt⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext (Nat.add_right_cancel h)
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hlt : j - 1 < n := by omega
    refine ⟨⟨j - 1, hlt⟩, Finset.mem_univ _, ?_⟩
    change (j - 1) + 1 = j
    exact Nat.sub_add_cancel hj'.1
  · intro i _
    rfl

/-- Factor `X ^ N` out of every monomial of degree at least `N`. -/
private lemma sum_monomial_Icc_factor (a : ℕ → ℂ) (N n : ℕ) :
    ∑ j ∈ Finset.Icc N n, monomial j (a j) =
      X ^ N * ∑ j ∈ Finset.Icc N n, monomial (j - N) (a j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjN : N ≤ j := (Finset.mem_Icc.mp hj).1
  have hexp : (X : ℂ[X]) ^ j = X ^ N * X ^ (j - N) := by
    rw [← pow_add, Nat.add_sub_cancel' hjN]
  calc monomial j (a j)
      = C (a j) * X ^ j := (C_mul_X_pow_eq_monomial).symm
    _ = C (a j) * (X ^ N * X ^ (j - N)) := by rw [hexp]
    _ = X ^ N * (C (a j) * X ^ (j - N)) := mul_left_comm _ _ _
    _ = X ^ N * monomial (j - N) (a j) := by rw [C_mul_X_pow_eq_monomial]

/-- On degrees `≤ k`, the image of `flowSeries n` under evaluation agrees with the truncation to orders `1, …, k`. -/
private lemma map_flowSeries_trunc {n k : ℕ} (hk : k ≤ n) (v : Fin n → ℂ) (gcoeff : ℕ → ℂ)
    (hv : ∀ i : Fin n, v i = gcoeff ((i : ℕ) + 1)) :
    (flowSeries n).map (MvPolynomial.eval v) =
      (∑ i ∈ Finset.Icc 1 k, monomial i (gcoeff i)) +
        X ^ (k + 1) * ∑ j ∈ Finset.Icc (k + 1) n, monomial (j - (k + 1)) (gcoeff j) := by
  unfold flowSeries
  rw [Polynomial.map_sum]
  simp_rw [map_monomial, MvPolynomial.eval_X, hv, sum_monomial_fin_eq_Icc]
  have hunion : Finset.Icc 1 k ∪ Finset.Icc (k + 1) n = Finset.Icc 1 n := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Icc]
    constructor
    · rintro (h | h) <;> omega
    · intro h
      by_cases hj : j ≤ k
      · left; constructor <;> omega
      · right; constructor <;> omega
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) n) := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj hj'
    simp only [Finset.mem_Icc] at hj hj'
    omega
  rw [← hunion, Finset.sum_union hdisj]
  congr 1
  exact sum_monomial_Icc_factor gcoeff (k + 1) n

/-- Coefficients of degree at most `k` in a power of `flowSeries` depend only on the coefficients of orders `1, …, k`. -/
private lemma eval_flowSeries_pow_coeff {n k m l : ℕ} (hk : k ≤ n) (hm : m ≤ k) (v : Fin n → ℂ)
    (gcoeff : ℕ → ℂ) (hv : ∀ i : Fin n, v i = gcoeff ((i : ℕ) + 1)) :
    MvPolynomial.eval v (((flowSeries n) ^ l).coeff m) =
      ((∑ i ∈ Finset.Icc 1 k, monomial i (gcoeff i)) ^ l).coeff m := by
  rw [← Polynomial.coeff_map (MvPolynomial.eval v) m, Polynomial.map_pow, map_flowSeries_trunc hk v gcoeff hv]
  exact coeff_pow_add_high _ _ (Nat.lt_succ_of_le hm)

/-- Evaluating `compositionSum` at the coefficients of orders `1, …, n` truncates to orders `1, …, k`. -/
private lemma eval_compositionSum_trunc {n k : ℕ} (hk : k ≤ n) (c : ℕ → ℕ → ℂ) (v : Fin n → ℂ)
    (gcoeff : ℕ → ℂ) (hv : ∀ i : Fin n, v i = gcoeff ((i : ℕ) + 1)) :
    MvPolynomial.eval v (compositionSum n c k) =
      ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k - j + 1),
        c j l * ((∑ i ∈ Finset.Icc 1 k, monomial i (gcoeff i)) ^ l).coeff (k - j) := by
  unfold compositionSum
  simp_rw [MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun l _ => ?_
  have hm : k - j ≤ k := Nat.sub_le _ _
  exact congrArg (fun t => c j l * t) (eval_flowSeries_pow_coeff hk hm v gcoeff hv)

/-- The Cauchy coefficient of positive order of a constant function vanishes. -/
private lemma cauchyTaylorCoeff_const_of_pos {ρ : ℝ} (hρ : 0 < ρ) (c : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    cauchyTaylorCoeff ρ (fun _ : ℂ => c) k = 0 := by
  unfold cauchyTaylorCoeff
  have hn : (-((k + 1 : ℕ) : ℤ)) ≠ (-1 : ℤ) := by
    intro h
    rw [neg_inj] at h
    have hk0 : k + 1 = 1 := by exact_mod_cast h
    omega
  have hfun : (fun w : ℂ => w⁻¹ ^ (k + 1) * c) = fun w => c * (w⁻¹ ^ (k + 1)) := by
    ext w
    ring
  have hcongr : (∮ w in C(0, ρ), w⁻¹ ^ (k + 1)) =
      ∮ w in C(0, ρ), (w - (0 : ℂ)) ^ (-((k + 1 : ℕ) : ℤ)) := by
    refine circleIntegral.integral_congr hρ.le fun z _ => ?_
    rw [sub_zero, zpow_neg, zpow_natCast]
    exact inv_pow z (k + 1)
  rw [hfun, circleIntegral.integral_const_mul, hcongr,
    circleIntegral.integral_sub_zpow_of_ne hn 0 0 ρ]
  simp

/-- Cauchy coefficients are additive for functions continuous on the circle. -/
private lemma cauchyTaylorCoeff_add {ρ : ℝ} (hρ : 0 < ρ) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (sphere (0 : ℂ) ρ)) (hg : ContinuousOn g (sphere (0 : ℂ) ρ)) (j : ℕ) :
    cauchyTaylorCoeff ρ (fun z => f z + g z) j = cauchyTaylorCoeff ρ f j + cauchyTaylorCoeff ρ g j := by
  unfold cauchyTaylorCoeff
  have hne : ∀ z ∈ sphere (0 : ℂ) ρ, z ≠ 0 := by
    intro z hz
    rw [mem_sphere, dist_zero_right] at hz
    exact norm_ne_zero_iff.mp (hz ▸ hρ.ne')
  have hker : ContinuousOn (fun z : ℂ => z⁻¹ ^ (j + 1)) (sphere (0 : ℂ) ρ) :=
    (continuousOn_id.inv₀ hne).pow _
  have hIf : CircleIntegrable (fun z => z⁻¹ ^ (j + 1) * f z) 0 ρ :=
    (hker.mul hf).circleIntegrable hρ.le
  have hIg : CircleIntegrable (fun z => z⁻¹ ^ (j + 1) * g z) 0 ρ :=
    (hker.mul hg).circleIntegrable hρ.le
  have heq : (fun z => z⁻¹ ^ (j + 1) * (f z + g z)) =
      fun z => (z⁻¹ ^ (j + 1) * f z) + (z⁻¹ ^ (j + 1) * g z) := by
    ext z
    ring
  rw [heq, circleIntegral.integral_add hIf hIg, mul_add]

/-! The dummy radius is the explicit majorant quotient below, hence positive. -/

private def initialMixedMajorant {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K : ℕ) : ℝ :=
  T.stateRadius +
    (∑ m ∈ dummyLeftIndices S K,
      (∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n) * T.fastRadius ^ (∑ i, m i)) +
    (∑ n ∈ dummyRightIndices S K,
      (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n) * T.fastRadius ^ (∑ i, n i)) +
    (∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
      T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i))

private lemma initialMixedMajorant_pos {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K : ℕ) : 0 < initialMixedMajorant T K := by
  unfold initialMixedMajorant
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

private def initialDummyPowerBound (S : AdditiveBSpec) : ℕ :=
  Nat.ceil (passageMargin (additiveBRoomData S))

private def initialDummyRadiusExp (S : AdditiveBSpec) (K : ℕ) : ℕ :=
  initialDummyPowerBound S * (K + 1) + 1

private def initialDriftMajorant {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K : ℕ) : ℝ :=
  1 + ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
    T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i)

private lemma initialDriftMajorant_pos {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K : ℕ) : 0 < initialDriftMajorant T K := by
  unfold initialDriftMajorant
  have h : 0 ≤ ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
      T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i) :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ =>
      mul_nonneg (mul_nonneg (T.majorant_nonnegative m n) (pow_nonneg T.fastRadius_positive.le _))
        (pow_nonneg T.fastRadius_positive.le _)
  linarith

private def initialDummyRadiusConst {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K : ℕ) : ℝ :=
  min (1 / 8)
    (min (T.stateRadius / (128 * initialMixedMajorant T K))
      (T.stateRadius / (576 * initialDriftMajorant T K))) /
    (2 : ℝ) ^ (initialDummyRadiusExp S K)

private lemma initialDummyRadiusConst_pos {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K : ℕ) : 0 < initialDummyRadiusConst T K := by
  unfold initialDummyRadiusConst
  have hm := initialMixedMajorant_pos T K
  have hd := initialDriftMajorant_pos T K
  have hs := T.stateRadius_positive
  refine div_pos (lt_min (by norm_num) (lt_min (div_pos hs (by positivity))
    (div_pos hs (by positivity)))) (pow_pos (by norm_num) _)

private def initialDummyRadius {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (K : ℕ)
    (Q : ℂ) : ℝ :=
  initialDummyRadiusConst T K / (1 + ‖Q‖) ^ (initialDummyRadiusExp S K)

private lemma initialDummyRadius_pos {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K : ℕ) (Q : ℂ) : 0 < initialDummyRadius T K Q := by
  unfold initialDummyRadius
  exact div_pos (initialDummyRadiusConst_pos T K) (pow_pos (by linarith [norm_nonneg Q]) _)

set_option maxHeartbeats 4000000 in
private lemma dummyRadius_eq_initial {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K : ℕ) (Q : ℂ) : dummyRadius T K Q = initialDummyRadius T K Q :=
  rfl

set_option maxHeartbeats 4000000 in
private lemma dummyRadius_pos_here {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K : ℕ) (Q : ℂ) : 0 < dummyRadius T K Q := by
  simpa only [dummyRadius_eq_initial] using initialDummyRadius_pos T K Q

set_option maxHeartbeats 4000000 in
/-- Above the passage cut, the pure-left state `u 0 0` solves the pure-left inversion at the inner endpoint, and for `1 ≤ k ≤ n` the
initial dummy-charge coefficient of order `k` plus a polynomial in the initial coefficients of orders `1, …, k` (coefficients: the state
derivatives at `u 0 0` of the dummy-charge coefficients of the inner retained transformation) vanishes; the term linear in the order `k` is
`∂_v τ_0 (u 0 0)` times it, the other terms involve orders `< k` only.
Proof sketch. The initial inversion `u P 0 + innerTransformB … P (u P 0) = z_in` holds on `ball 0 (2ρ)` (`isDummyTruncatedFlow_iff`);
take `cauchyTaylorCoeff ρ · k` of both sides (linearity: both functions analytic, `dummyFlow_regular` (d)): the right side gives `[k = 0] z_in`
(Cauchy coefficient of a constant). Order `0`: value at `P = 0`. Order `k ≥ 1`: `cauchyTaylorCoeff_comp` with `F P v := innerTransformB … P v`,
`g := fun P => u P 0`, and the polynomial matching as in `dummyFlow_recursion`. Source: `06-additive.tex:1160–1169`. -/
theorem dummyFlow_initial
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
    u 0 0 + innerTransformB T n upper ‖q‖ (16 * R) q Q y 0 (u 0 0) = y.2.2.2.2.1 ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n →
      cauchyTaylorCoeff ρ (fun P => u P 0) k +
        MvPolynomial.eval (fun i : Fin n => cauchyTaylorCoeff ρ (fun P => u P 0) ((i : ℕ) + 1))
          (compositionSum n (stateTaylorCoeff (innerChargeCoeff T n upper R q Q y) (u 0 0)) k) = 0 := by
  intro ρ
  have hρ : 0 < ρ := dummyRadius_pos_here T n Q
  obtain ⟨-, hana, hrest⟩ := (isDummyTruncatedFlow_iff T n upper R q Q y u).mp hu
  have hjoint :=
    (dummyFlow_regular P hc' hcc Pc upper n hqQ hcut hy hR₁ hR₂ hu).2.2.2.1
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) (2 * ρ) := mem_ball_self (by linarith)
  refine ⟨(hrest 0 h0mem).1, ?_⟩
  intro k hk1 hkn
  set g : ℂ → ℂ := fun z => u z 0
  set F : ℂ → ℂ → ℂ := fun P v => innerTransformB T n upper ‖q‖ (16 * R) q Q y P v
  set c₀ : ℂ := (S.stateCenter : ℂ)
  set s : ℝ := T.stateRadius
  have hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) (2 * ρ)) :=
    hana 0 (left_mem_Icc.mpr zero_le_one)
  have hgc : ∀ z ∈ ball (0 : ℂ) (2 * ρ), ‖g z - c₀‖ ≤ s / 2 := by
    intro z hz
    simpa [g, c₀, s] using ((hrest z hz).2 0 (left_mem_Icc.mpr zero_le_one)).1
  have hF : AnalyticOnNhd ℂ (fun Pv : ℂ × ℂ => F Pv.1 Pv.2)
      (ball (0 : ℂ) (2 * ρ) ×ˢ ball c₀ s) :=
    hjoint
  have hFg : AnalyticOnNhd ℂ (fun z => F z (g z)) (ball (0 : ℂ) (2 * ρ)) := by
    intro z hz
    have hstate : ‖g z - c₀‖ < s := by linarith [hgc z hz, T.stateRadius_positive]
    have hmem : (z, g z) ∈ ball (0 : ℂ) (2 * ρ) ×ˢ ball c₀ s := by
      refine ⟨hz, ?_⟩
      simpa [mem_ball, dist_eq_norm] using hstate
    exact (hF (z, g z) hmem).comp_of_eq (analyticAt_id.prod (hg z hz)) rfl
  have hsphere : sphere (0 : ℂ) ρ ⊆ ball (0 : ℂ) (2 * ρ) := by
    intro z hz
    rw [mem_sphere, dist_zero_right] at hz
    rw [mem_ball, dist_zero_right, hz]
    linarith
  have hgC : ContinuousOn g (sphere (0 : ℂ) ρ) := hg.continuousOn.mono hsphere
  have hFgC : ContinuousOn (fun z => F z (g z)) (sphere (0 : ℂ) ρ) :=
    hFg.continuousOn.mono hsphere
  have hsum_eq : cauchyTaylorCoeff ρ (fun z => g z + F z (g z)) k =
      cauchyTaylorCoeff ρ (fun _ : ℂ => y.2.2.2.2.1) k := by
    unfold cauchyTaylorCoeff
    congr 1
    refine circleIntegral.integral_congr hρ.le fun z hz => ?_
    dsimp [g, F]
    rw [(hrest z (hsphere hz)).1]
  have hadd := cauchyTaylorCoeff_add hρ hgC hFgC k
  have hzero : cauchyTaylorCoeff ρ g k + cauchyTaylorCoeff ρ (fun z => F z (g z)) k = 0 := by
    rw [← hadd, hsum_eq, cauchyTaylorCoeff_const_of_pos hρ _ hk1]
  have hcomp := cauchyTaylorCoeff_comp hρ hF hg hgc k
  have hpoly := eval_compositionSum_trunc hkn
    (stateTaylorCoeff (innerChargeCoeff T n upper R q Q y) (u 0 0))
    (fun i : Fin n => cauchyTaylorCoeff ρ g ((i : ℕ) + 1))
    (fun i => cauchyTaylorCoeff ρ g i) (fun _ => rfl)
  rw [hcomp] at hzero
  rw [hpoly]
  exact hzero

end Hilbert16.AdditiveB
