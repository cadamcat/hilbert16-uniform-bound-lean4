import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms.Basic
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyMirror
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.TransferDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveRightCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Entry
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Explicit evaluation of the dummy-charge Cauchy coefficients

Linearity, monomial extraction, Cauchy derivative identity and weighted-tail cancellation for
`cauchyTaylorCoeff`, yielding explicit finite-sum formulas for `driftChargeCoeff`,
`driftRecursionCoeff`, `innerChargeCoeff`, `outerChargeCoeff`, and their state Taylor
coefficients.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-! ### 1. Linearity, monomials, and `O(P^{K+1})` vanishing for `cauchyTaylorCoeff` -/

theorem cauchyTaylorCoeff_congr_sphere {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : ℂ → ℂ}
    (hfg : EqOn f g (Metric.sphere (0 : ℂ) ρ)) (j : ℕ) :
    cauchyTaylorCoeff ρ f j = cauchyTaylorCoeff ρ g j := by
  unfold cauchyTaylorCoeff
  congr 1
  exact circleIntegral.integral_congr hρ fun w hw => by rw [hfg hw]

theorem cauchyTaylorCoeff_zero_fun (ρ : ℝ) (j : ℕ) :
    cauchyTaylorCoeff ρ (fun _ => 0) j = 0 := by
  unfold cauchyTaylorCoeff
  simp [circleIntegral]

theorem cauchyTaylorCoeff_const_mul (ρ : ℝ) (c : ℂ) (f : ℂ → ℂ) (j : ℕ) :
    cauchyTaylorCoeff ρ (fun w => c * f w) j = c * cauchyTaylorCoeff ρ f j := by
  unfold cauchyTaylorCoeff
  have hfun : (fun w : ℂ => w⁻¹ ^ (j + 1) * (c * f w)) =
      fun w => c * (w⁻¹ ^ (j + 1) * f w) := by
    ext w; ring
  rw [hfun, circleIntegral.integral_const_mul]
  ring

theorem cauchyTaylorCoeff_mul_const (ρ : ℝ) (f : ℂ → ℂ) (c : ℂ) (j : ℕ) :
    cauchyTaylorCoeff ρ (fun w => f w * c) j = cauchyTaylorCoeff ρ f j * c := by
  have hfun : (fun w : ℂ => f w * c) = fun w => c * f w := by ext w; ring
  rw [hfun, cauchyTaylorCoeff_const_mul, mul_comm]

private lemma circleIntegrable_inv_pow_mul {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) ρ)) (j : ℕ) :
    CircleIntegrable (fun w => w⁻¹ ^ (j + 1) * f w) 0 ρ := by
  refine ContinuousOn.circleIntegrable hρ.le ?_
  have hinv : ContinuousOn (fun w : ℂ => w⁻¹ ^ (j + 1)) (Metric.sphere (0 : ℂ) ρ) := by
    refine (continuousOn_id.inv₀ ?_).pow (j + 1)
    intro w hw h0
    dsimp at h0
    have hnorm : ‖w‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    rw [h0, norm_zero] at hnorm
    linarith
  exact hinv.mul hf

theorem cauchyTaylorCoeff_add {ρ : ℝ} (hρ : 0 < ρ) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) ρ))
    (hg : ContinuousOn g (Metric.sphere (0 : ℂ) ρ)) (j : ℕ) :
    cauchyTaylorCoeff ρ (fun w => f w + g w) j =
      cauchyTaylorCoeff ρ f j + cauchyTaylorCoeff ρ g j := by
  unfold cauchyTaylorCoeff
  have hfun : (fun w : ℂ => w⁻¹ ^ (j + 1) * (f w + g w)) =
      fun w => w⁻¹ ^ (j + 1) * f w + w⁻¹ ^ (j + 1) * g w := by
    ext w; ring
  rw [hfun, circleIntegral.integral_add (circleIntegrable_inv_pow_mul hρ hf j)
    (circleIntegrable_inv_pow_mul hρ hg j), mul_add]

theorem cauchyTaylorCoeff_sub {ρ : ℝ} (hρ : 0 < ρ) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) ρ))
    (hg : ContinuousOn g (Metric.sphere (0 : ℂ) ρ)) (j : ℕ) :
    cauchyTaylorCoeff ρ (fun w => f w - g w) j =
      cauchyTaylorCoeff ρ f j - cauchyTaylorCoeff ρ g j := by
  unfold cauchyTaylorCoeff
  have hfun : (fun w : ℂ => w⁻¹ ^ (j + 1) * (f w - g w)) =
      fun w => w⁻¹ ^ (j + 1) * f w - w⁻¹ ^ (j + 1) * g w := by
    ext w; ring
  rw [hfun, circleIntegral.integral_sub (circleIntegrable_inv_pow_mul hρ hf j)
    (circleIntegrable_inv_pow_mul hρ hg j), mul_sub]

theorem cauchyTaylorCoeff_finset_sum {ι : Type*} {ρ : ℝ} (hρ : 0 < ρ) (s : Finset ι)
    (F : ι → ℂ → ℂ) (hF : ∀ i ∈ s, ContinuousOn (F i) (Metric.sphere (0 : ℂ) ρ)) (j : ℕ) :
    cauchyTaylorCoeff ρ (fun w => ∑ i ∈ s, F i w) j =
      ∑ i ∈ s, cauchyTaylorCoeff ρ (F i) j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using cauchyTaylorCoeff_zero_fun ρ j
  | @insert i₀ s hi₀ ih =>
      have hc0 : ContinuousOn (F i₀) (Metric.sphere (0 : ℂ) ρ) :=
        hF i₀ (Finset.mem_insert_self i₀ s)
      have hcs : ContinuousOn (fun w => ∑ i ∈ s, F i w) (Metric.sphere (0 : ℂ) ρ) :=
        continuousOn_finsetSum s fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have hfun : (fun w => ∑ i ∈ insert i₀ s, F i w) =
          fun w => F i₀ w + ∑ i ∈ s, F i w := by
        ext w; exact Finset.sum_insert hi₀
      rw [hfun, cauchyTaylorCoeff_add hρ hc0 hcs,
        ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hi₀]

/-- Cauchy coefficient of a single monomial `c * w ^ m` on `C(0, ρ)` (`0 < ρ`). -/
theorem cauchyTaylorCoeff_monomial {ρ : ℝ} (hρ : 0 < ρ) (c : ℂ) (m j : ℕ) :
    cauchyTaylorCoeff ρ (fun w => c * w ^ m) j = if m = j then c else 0 := by
  rw [cauchyTaylorCoeff_const_mul]
  unfold cauchyTaylorCoeff
  have hcongr : EqOn (fun w : ℂ => w⁻¹ ^ (j + 1) * w ^ m)
      (fun w : ℂ => (w - 0) ^ ((m : ℤ) - ((j : ℤ) + 1))) (Metric.sphere (0 : ℂ) ρ) := by
    intro w hw
    have hw_ne : w ≠ 0 := by
      intro h0
      have hnorm : ‖w‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hw
      rw [h0, norm_zero] at hnorm
      linarith
    dsimp only
    rw [sub_zero, zpow_sub₀ hw_ne, zpow_natCast,
      show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, inv_pow, div_eq_inv_mul]
  rw [circleIntegral.integral_congr hρ.le hcongr]
  by_cases hmj : m = j
  · subst hmj
    have hexp : ((m : ℤ) - ((m : ℤ) + 1)) = -1 := by ring
    rw [hexp]
    have hfun : (fun w : ℂ => (w - 0) ^ (-1 : ℤ)) = fun w => (w - 0)⁻¹ := by
      ext w; exact zpow_neg_one (w - 0)
    rw [hfun, circleIntegral.integral_sub_center_inv 0 hρ.ne']
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    rw [inv_mul_cancel₀ h2pi_ne]
    simp
  · have hexp_ne : ((m : ℤ) - ((j : ℤ) + 1)) ≠ -1 := by
      intro h
      apply hmj
      omega
    rw [circleIntegral.integral_sub_zpow_of_ne hexp_ne 0 0 ρ]
    simp [hmj]

theorem cauchyTaylorCoeff_bound_pub {ρ B : ℝ} (hρ : 0 < ρ)
    {f : ℂ → ℂ} (hf_bound : ∀ w ∈ Metric.sphere (0 : ℂ) ρ, ‖f w‖ ≤ B) (j : ℕ) :
    ‖cauchyTaylorCoeff ρ f j‖ ≤ B / ρ ^ j := by
  unfold cauchyTaylorCoeff
  have h2pi : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by simp
  rw [norm_mul, h2pi]
  have hint : ∀ w ∈ Metric.sphere (0 : ℂ) ρ,
      ‖w⁻¹ ^ (j + 1) * f w‖ ≤ ρ⁻¹ ^ (j + 1) * B := by
    intro w hw
    have hwnorm : ‖w‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    rw [norm_mul, norm_pow, norm_inv, hwnorm]
    exact mul_le_mul_of_nonneg_left (hf_bound w hw) (by positivity)
  have hcircle := circleIntegral.norm_integral_le_of_norm_le_const hρ.le hint
  have hpi : 0 ≤ (2 * Real.pi)⁻¹ := by positivity [Real.pi_pos]
  calc (2 * Real.pi)⁻¹ * ‖∮ w in C(0, ρ), w⁻¹ ^ (j + 1) * f w‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * ρ * (ρ⁻¹ ^ (j + 1) * B)) :=
        mul_le_mul_of_nonneg_left hcircle hpi
    _ = B / ρ ^ j := by
        have hpi_ne : (2 * Real.pi) ≠ 0 := by positivity [Real.pi_pos]
        have hρ_ne : ρ ≠ 0 := hρ.ne'
        rw [pow_succ, inv_pow]
        field_simp [hpi_ne, hρ_ne]

/-- On an analytic disk `ball 0 R'` (`0 < ρ < R'`), `cauchyTaylorCoeff ρ f j` equals
`iteratedDeriv j f 0 / j!`. -/
theorem cauchyTaylorCoeff_eq_iteratedDeriv_div_factorial {ρ R' : ℝ} (hρ : 0 < ρ) (hR : ρ < R')
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R')) (j : ℕ) :
    cauchyTaylorCoeff ρ f j = iteratedDeriv j f 0 / (j.factorial : ℂ) := by
  have hdiff : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) ρ) :=
    hf.differentiableOn.mono (Metric.closedBall_subset_ball hR)
  have key := hdiff.circleIntegral_one_div_sub_center_pow_smul hρ j
  have hfun : (fun z : ℂ => (1 / (z - 0) ^ (j + 1)) • f z) =
      fun z => z⁻¹ ^ (j + 1) * f z := by
    ext z
    rw [sub_zero, one_div, inv_pow, smul_eq_mul]
  rw [hfun, smul_eq_mul] at key
  unfold cauchyTaylorCoeff
  rw [key]
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hfac_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [h2pi_ne, hfac_ne]

/-- If `g` is analytic on `ball 0 R'` (`0 < ρ < R'`) and satisfies `‖g z‖ ≤ B * ‖z‖ ^ (K + 1)`
for all `‖z‖ ≤ ρ`, then `cauchyTaylorCoeff ρ g j = 0` for every `j ≤ K`. -/
theorem cauchyTaylorCoeff_eq_zero_of_norm_le_pow {ρ R' B : ℝ} (hρ : 0 < ρ) (hR : ρ < R')
    (hB : 0 ≤ B) {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) R'))
    {K : ℕ} (hbd : ∀ z : ℂ, ‖z‖ ≤ ρ → ‖g z‖ ≤ B * ‖z‖ ^ (K + 1))
    {j : ℕ} (hj : j ≤ K) :
    cauchyTaylorCoeff ρ g j = 0 := by
  by_contra hne
  set δ : ℝ := ‖cauchyTaylorCoeff ρ g j‖
  have hδ : 0 < δ := norm_pos_iff.mpr hne
  set r : ℝ := min (ρ / 2) (min (1 / 2) (δ / (2 * (B + 1))))
  have hr_pos : 0 < r :=
    lt_min (half_pos hρ) (lt_min (by norm_num) (div_pos hδ (by linarith)))
  have hr_lt_ρ : r < ρ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ)
  have hr_le_one : r ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))
  have hr_B : (B + 1) * r ≤ δ / 2 := by
    have hle : r ≤ δ / (2 * (B + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ B + 1)
    have hB1_ne : B + 1 ≠ 0 := by linarith
    have hrhs : (B + 1) * (δ / (2 * (B + 1))) = δ / 2 := by field_simp [hB1_ne]
    rwa [hrhs] at hmul
  have heq : cauchyTaylorCoeff ρ g j = cauchyTaylorCoeff r g j := by
    rw [cauchyTaylorCoeff_eq_iteratedDeriv_div_factorial hρ hR hg j,
      cauchyTaylorCoeff_eq_iteratedDeriv_div_factorial hr_pos (hr_lt_ρ.trans hR) hg j]
  have hsphere : ∀ w ∈ Metric.sphere (0 : ℂ) r, ‖g w‖ ≤ B * r ^ (K + 1) := by
    intro w hw
    have hwnorm : ‖w‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    rw [← hwnorm]
    exact hbd w (hwnorm.le.trans hr_lt_ρ.le)
  have hcauchy := cauchyTaylorCoeff_bound_pub hr_pos hsphere j
  have hdiv : B * r ^ (K + 1) / r ^ j = B * r ^ (K + 1 - j) := by
    have hrj_ne : r ^ j ≠ 0 := pow_ne_zero j hr_pos.ne'
    rw [div_eq_iff hrj_ne, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hpow_le : r ^ (K + 1 - j) ≤ r := by
    have hsub : K + 1 - j = (K - j) + 1 := by omega
    rw [hsub, pow_succ]
    calc r ^ (K - j) * r ≤ 1 * r :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hr_pos.le hr_le_one) hr_pos.le
      _ = r := one_mul r
  have hδ_le : δ ≤ δ / 2 := by
    calc δ = ‖cauchyTaylorCoeff r g j‖ := by dsimp [δ]; rw [heq]
      _ ≤ B * r ^ (K + 1) / r ^ j := hcauchy
      _ = B * r ^ (K + 1 - j) := hdiv
      _ ≤ B * r := mul_le_mul_of_nonneg_left hpow_le hB
      _ ≤ (B + 1) * r := mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
      _ ≤ δ / 2 := hr_B
  linarith

/-! ### 2. Weighted fast-monomial scaling and tail-minus-truncation cancellation -/

theorem fastMonomial_weighted_pow {k : ℕ} (base : ComplexSpace k) (wt : Fin k → ℕ)
    (P : ℂ) (m : Fin k → ℕ) :
    fastMonomial (fun i => base i * P ^ wt i) m =
      fastMonomial base m * P ^ (∑ i, wt i * m i) := by
  unfold fastMonomial
  calc ∏ i : Fin k, (base i * P ^ wt i) ^ m i
      = ∏ i : Fin k, (base i ^ m i * P ^ (wt i * m i)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [mul_pow, ← pow_mul]
    _ = (∏ i : Fin k, base i ^ m i) * ∏ i : Fin k, P ^ (wt i * m i) := Finset.prod_mul_distrib
    _ = (∏ i : Fin k, base i ^ m i) * P ^ (∑ i : Fin k, wt i * m i) := by
        rw [Finset.prod_pow_eq_pow_sum]

private lemma mem_weightedFinset_iff {k : ℕ} (wt : Fin k → ℕ) (hwt : ∀ i, 1 ≤ wt i)
    (K : ℕ) (m : Fin k → ℕ) :
    m ∈ (((Finset.univ : Finset (Fin k → Fin (K + 1))).image
      (fun m i => (m i).val)).filter (fun m => (∑ i, wt i * m i) ≤ K)) ↔
      (∑ i, wt i * m i) ≤ K := by
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  refine ⟨fun i => ⟨m i, Nat.lt_succ_of_le ?_⟩, Finset.mem_univ _, rfl⟩
  calc m i = 1 * m i := (one_mul _).symm
    _ ≤ wt i * m i := Nat.mul_le_mul_right (m i) (hwt i)
    _ ≤ ∑ l, wt l * m l :=
        Finset.single_le_sum (f := fun l => wt l * m l) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
    _ ≤ K := h

theorem mem_dummyLeftIndices_iff (S : AdditiveBSpec) (K : ℕ) (m : Fin S.left.count → ℕ) :
    m ∈ dummyLeftIndices S K ↔ (∑ i, S.left.weight i * m i) ≤ K :=
  mem_weightedFinset_iff S.left.weight S.left.positive K m

theorem mem_dummyRightIndices_iff (S : AdditiveBSpec) (K : ℕ) (n : Fin S.right.count → ℕ) :
    n ∈ dummyRightIndices S K ↔ (∑ i, S.right.weight i * n i) ≤ K :=
  mem_weightedFinset_iff S.right.weight S.right.positive K n

/-- Generic tail-minus-truncation cancellation at Cauchy orders `j ≤ K`. -/
theorem cauchyTaylorCoeff_tail_sub_trunc_eq_zero {k : ℕ} {ρ R_fast : ℝ}
    (hρ : 0 < ρ) (hRf : 0 < R_fast)
    (base : ComplexSpace k) (wt : Fin k → ℕ) (hwt : ∀ i, 1 ≤ wt i)
    (hprof_ball : ‖(fun i => base i * (ρ : ℂ) ^ wt i : ComplexSpace k)‖ ≤ R_fast)
    (c : (Fin k → ℕ) → ℂ) (M : (Fin k → ℕ) → ℝ)
    (hM_nn : ∀ m, 0 ≤ M m) (hcM : ∀ m, ‖c m‖ ≤ M m)
    (hsum_M : Summable (fun m => R_fast ^ (∑ i, m i) * M m))
    {S_full : ℂ → ℂ}
    (hfull_an : AnalyticOnNhd ℂ S_full (Metric.ball (0 : ℂ) (2 * ρ)))
    (hfull_sum : ∀ P : ℂ, ‖P‖ ≤ ρ →
      HasSum (fun m => c m * fastMonomial (fun i => base i * P ^ wt i) m) (S_full P))
    (K : ℕ) {j : ℕ} (hj : j ≤ K) :
    cauchyTaylorCoeff ρ
      (fun P => S_full P - ∑ m ∈ (((Finset.univ : Finset (Fin k → Fin (K + 1))).image
        (fun m i => (m i).val)).filter (fun m => (∑ i, wt i * m i) ≤ K)),
        c m * fastMonomial (fun i => base i * P ^ wt i) m) j = 0 := by
  classical
  set s := (((Finset.univ : Finset (Fin k → Fin (K + 1))).image
    (fun m i => (m i).val)).filter (fun m => (∑ i, wt i * m i) ≤ K))
  have htrunc_an : AnalyticOnNhd ℂ
      (fun P : ℂ => ∑ m ∈ s, c m * fastMonomial (fun i => base i * P ^ wt i) m)
      (Metric.ball (0 : ℂ) (2 * ρ)) := by
    have hterm_an : ∀ m : Fin k → ℕ, AnalyticOnNhd ℂ
        (fun P : ℂ => c m * fastMonomial (fun i => base i * P ^ wt i) m)
        (Metric.ball (0 : ℂ) (2 * ρ)) := by
      intro m
      have heq : (fun P : ℂ => c m * fastMonomial (fun i => base i * P ^ wt i) m) =
          fun P => (c m * fastMonomial base m) * P ^ (∑ i, wt i * m i) := by
        ext P; rw [fastMonomial_weighted_pow]; ring
      rw [heq]
      exact analyticOnNhd_const.mul (analyticOnNhd_id.pow _)
    have hsum_an : ∀ t : Finset (Fin k → ℕ), AnalyticOnNhd ℂ
        (fun P : ℂ => ∑ m ∈ t, c m * fastMonomial (fun i => base i * P ^ wt i) m)
        (Metric.ball (0 : ℂ) (2 * ρ)) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simpa only [Finset.sum_empty] using analyticOnNhd_const
      | cons m₀ t hm₀ ih =>
          have hfun : (fun P : ℂ => ∑ m ∈ Finset.cons m₀ t hm₀,
              c m * fastMonomial (fun i => base i * P ^ wt i) m) =
              fun P => c m₀ * fastMonomial (fun i => base i * P ^ wt i) m₀ +
                ∑ m ∈ t, c m * fastMonomial (fun i => base i * P ^ wt i) m := by
            ext P; exact Finset.sum_cons hm₀
          rw [hfun]
          exact (hterm_an m₀).add ih
    exact hsum_an s
  let C_tot : ℝ := (∑' m, R_fast ^ (∑ i, m i) * M m) * ρ⁻¹ ^ (K + 1)
  have hC_tot_nn : 0 ≤ C_tot :=
    mul_nonneg (tsum_nonneg fun m => mul_nonneg (pow_nonneg hRf.le _) (hM_nn m)) (by positivity)
  refine cauchyTaylorCoeff_eq_zero_of_norm_le_pow hρ (by linarith : ρ < 2 * ρ) hC_tot_nn
    (hfull_an.sub htrunc_an) ?_ hj
  intro P hP
  let f : (Fin k → ℕ) → ℂ := fun m => c m * fastMonomial (fun i => base i * P ^ wt i) m
  have hf_full : HasSum f (S_full P) := hfull_sum P hP
  have hf_fin : HasSum (fun m => if m ∈ s then f m else 0) (∑ m ∈ s, f m) := by
    have hite : (fun m => if m ∈ s then f m else 0) =
        fun m => ∑ x ∈ s, if m = x then f x else 0 := by
      ext m
      simp only [Finset.sum_ite_eq]
    rw [hite]
    exact hasSum_sum fun x _ => hasSum_ite_eq x (f x)
  have hf_compl : HasSum (fun m => if m ∈ s then 0 else f m) (S_full P - ∑ m ∈ s, f m) := by
    have hsub := hf_full.sub hf_fin
    have hfun : (fun m => f m - (if m ∈ s then f m else 0)) =
        fun m => if m ∈ s then 0 else f m := by
      ext m; split_ifs <;> simp
    rwa [hfun] at hsub
  change ‖S_full P - ∑ m ∈ s, f m‖ ≤ C_tot * ‖P‖ ^ (K + 1)
  rw [← hf_compl.tsum_eq]
  let profρ : ComplexSpace k := fun i => base i * (ρ : ℂ) ^ wt i
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hprof_eq : (fun i => base i * P ^ wt i) =
      fun i => profρ i * (P / (ρ : ℂ)) ^ wt i := by
    ext i
    dsimp [profρ]
    rw [mul_assoc, ← mul_pow, mul_div_cancel₀ P hρ_ne]
  let B_term : (Fin k → ℕ) → ℝ := fun m =>
    (R_fast ^ (∑ i, m i) * M m) * (ρ⁻¹ ^ (K + 1) * ‖P‖ ^ (K + 1))
  have hB_summable : Summable B_term := hsum_M.mul_right _
  have hterm_le : ∀ m : Fin k → ℕ, ‖if m ∈ s then (0 : ℂ) else f m‖ ≤ B_term m := by
    intro m
    by_cases hm : m ∈ s
    · simp only [hm, ite_true, norm_zero]
      exact mul_nonneg (mul_nonneg (pow_nonneg hRf.le _) (hM_nn m)) (by positivity)
    · simp only [hm, ite_false]
      have hgt : K + 1 ≤ ∑ i, wt i * m i := by
        have hnot := mt (mem_weightedFinset_iff wt hwt K m).mpr hm
        omega
      dsimp [f]
      rw [hprof_eq, fastMonomial_weighted_pow, norm_mul, norm_mul, norm_pow, norm_div,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
      have hmon_bd : ‖fastMonomial profρ m‖ ≤ R_fast ^ (∑ i, m i) :=
        fastMonomial_norm_le hRf.le hprof_ball m
      have hrat_le_one : ‖P‖ / ρ ≤ 1 := (div_le_one hρ).mpr hP
      have hrat_nn : 0 ≤ ‖P‖ / ρ := div_nonneg (norm_nonneg P) hρ.le
      have hpow_le : (‖P‖ / ρ) ^ (∑ i, wt i * m i) ≤ ρ⁻¹ ^ (K + 1) * ‖P‖ ^ (K + 1) := by
        have hsplit : ∑ i, wt i * m i = (∑ i, wt i * m i - (K + 1)) + (K + 1) :=
          (Nat.sub_add_cancel hgt).symm
        rw [hsplit, pow_add]
        calc (‖P‖ / ρ) ^ (∑ i, wt i * m i - (K + 1)) * (‖P‖ / ρ) ^ (K + 1)
            ≤ 1 * (‖P‖ / ρ) ^ (K + 1) :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hrat_nn hrat_le_one) (pow_nonneg hrat_nn _)
          _ = ρ⁻¹ ^ (K + 1) * ‖P‖ ^ (K + 1) := by
              rw [one_mul, div_eq_inv_mul, mul_pow]
      calc ‖c m‖ * (‖fastMonomial profρ m‖ * (‖P‖ / ρ) ^ (∑ i, wt i * m i))
          = (‖fastMonomial profρ m‖ * ‖c m‖) * (‖P‖ / ρ) ^ (∑ i, wt i * m i) := by ring
        _ ≤ (R_fast ^ (∑ i, m i) * M m) * (ρ⁻¹ ^ (K + 1) * ‖P‖ ^ (K + 1)) :=
            mul_le_mul (mul_le_mul hmon_bd (hcM m) (norm_nonneg _) (pow_nonneg hRf.le _))
              hpow_le (pow_nonneg hrat_nn _)
              (mul_nonneg (pow_nonneg hRf.le _) (hM_nn m))
  calc ‖∑' m, if m ∈ s then (0 : ℂ) else f m‖
      ≤ ∑' m, ‖if m ∈ s then (0 : ℂ) else f m‖ :=
        norm_tsum_le_tsum_norm hf_compl.summable.norm
    _ ≤ ∑' m, B_term m := Summable.tsum_le_tsum hterm_le hf_compl.summable.norm hB_summable
    _ = C_tot * ‖P‖ ^ (K + 1) := by
        dsimp [B_term, C_tot]
        rw [tsum_mul_right]
        ring

/-! ### 3. Explicit formulas for `driftChargeCoeff` and `driftRecursionCoeff` -/

theorem outerLeftProfilesB_eq_mul_pow (S : AdditiveBSpec) (q w : ℂ)
    (e : ComplexSpace S.left.count) (P : ℂ) :
    outerLeftProfilesB S q w e P =
      fun j => outerLeftProfilesB S q w e 1 j * P ^ S.left.weight j := by
  ext j
  simp [outerLeftProfilesB]

theorem innerRightProfilesB_eq_mul_pow (S : AdditiveBSpec) (q Q : ℂ)
    (d : ComplexSpace S.right.count) (P : ℂ) :
    innerRightProfilesB S q Q d P =
      fun j => innerRightProfilesB S q Q d 1 j * P ^ S.right.weight j := by
  ext j
  simp [innerRightProfilesB]

/-- Explicit finite-sum evaluation of `driftChargeCoeff` for every `j`, `p`, and `v`. -/
theorem driftChargeCoeff_eq {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K : ℕ) (upper : Bool) (R : ℝ) (q Q p : ℂ) (y : AdditiveBBoundedPoint S) (j : ℕ) (v : ℂ) :
    driftChargeCoeff T K upper R q Q p y j v =
      if j = 0 then 0
      else
        ∑ m ∈ (dummyLeftIndices S K).filter (fun m => (∑ i, S.left.weight i * m i) = j),
          ∑ n' ∈ (dummyRightIndices S K).filter (fun n' => (∑ i, S.right.weight i * n' i) = j),
            T.driftCoefficient upper ‖q‖ (16 * R) (Fin.append m n') (passagePointB S q Q p y v) *
              fastMonomial (outerLeftProfilesB S q p y.2.2.1 1) m *
              fastMonomial (outerRightProfilesB S Q p y.2.2.2.1) n' := by
  have hρ : 0 < dummyRadius T K Q := dummyRadius_pos T K Q
  unfold driftChargeCoeff driftB retainedDrift
  have hpoly : (fun P : ℂ => ∑ m ∈ dummyLeftIndices S K, ∑ n' ∈ dummyRightIndices S K,
      T.driftCoefficient upper ‖q‖ (16 * R) (Fin.append m n') (passagePointB S q Q p y v) *
        fastMonomial (outerLeftProfilesB S q p y.2.2.1 P) m *
        fastMonomial (outerRightProfilesB S Q p y.2.2.2.1) n') =
      fun P => ∑ m ∈ dummyLeftIndices S K,
        (∑ n' ∈ dummyRightIndices S K,
          T.driftCoefficient upper ‖q‖ (16 * R) (Fin.append m n') (passagePointB S q Q p y v) *
            fastMonomial (outerLeftProfilesB S q p y.2.2.1 1) m *
            fastMonomial (outerRightProfilesB S Q p y.2.2.2.1) n') *
          P ^ (∑ i, S.left.weight i * m i) := by
    ext P
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n' _ => ?_
    rw [outerLeftProfilesB_eq_mul_pow, fastMonomial_weighted_pow]
    ring
  have hc_poly : ∀ m ∈ dummyLeftIndices S K, ContinuousOn (fun P : ℂ =>
      (∑ n' ∈ dummyRightIndices S K,
        T.driftCoefficient upper ‖q‖ (16 * R) (Fin.append m n') (passagePointB S q Q p y v) *
          fastMonomial (outerLeftProfilesB S q p y.2.2.1 1) m *
          fastMonomial (outerRightProfilesB S Q p y.2.2.2.1) n') *
        P ^ (∑ i, S.left.weight i * m i)) (Metric.sphere (0 : ℂ) (dummyRadius T K Q)) :=
    fun _ _ => continuousOn_const.mul (continuousOn_id.pow _)
  rw [hpoly, cauchyTaylorCoeff_finset_sum hρ _ _ hc_poly]
  have hmon : ∀ m ∈ dummyLeftIndices S K,
      cauchyTaylorCoeff (dummyRadius T K Q)
        (fun P => (∑ n' ∈ dummyRightIndices S K,
          T.driftCoefficient upper ‖q‖ (16 * R) (Fin.append m n') (passagePointB S q Q p y v) *
            fastMonomial (outerLeftProfilesB S q p y.2.2.1 1) m *
            fastMonomial (outerRightProfilesB S Q p y.2.2.2.1) n') *
          P ^ (∑ i, S.left.weight i * m i)) j =
      if (∑ i, S.left.weight i * m i) = j then
        ∑ n' ∈ dummyRightIndices S K,
          T.driftCoefficient upper ‖q‖ (16 * R) (Fin.append m n') (passagePointB S q Q p y v) *
            fastMonomial (outerLeftProfilesB S q p y.2.2.1 1) m *
            fastMonomial (outerRightProfilesB S Q p y.2.2.2.1) n'
      else 0 := fun m _ => cauchyTaylorCoeff_monomial hρ _ _ j
  rw [Finset.sum_congr rfl hmon, ← Finset.sum_filter]
  split_ifs with hj0
  · subst hj0
    refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n' _ => ?_
    have hleft : additiveLeftCharge S (Fin.append m n') = 0 := by
      have hm_eq : (∑ i, S.left.weight i * m i) = 0 := (Finset.mem_filter.mp hm).2
      simpa [additiveLeftCharge, Fin.append_left] using hm_eq
    rw [T.drift_support _ _ _ _ _ (Or.inl hleft), zero_mul, zero_mul]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm_eq : (∑ i, S.left.weight i * m i) = j := (Finset.mem_filter.mp hm).2
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n' _ => ?_
    split_ifs with hn'_eq
    · rfl
    · have himb : additiveImbalance S (Fin.append m n') ≠ 0 := by
        unfold additiveImbalance
        have hl : additiveLeftCharge S (Fin.append m n') = j := by
          simpa [additiveLeftCharge, Fin.append_left] using hm_eq
        have hr : additiveRightCharge S (Fin.append m n') = ∑ i, S.right.weight i * n' i := by
          simp [additiveRightCharge, Fin.append_right]
        rw [hl, hr]
        omega
      rw [T.drift_support _ _ _ _ _ (Or.inr himb), zero_mul, zero_mul]

@[simp]
theorem driftChargeCoeff_zero {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K : ℕ) (upper : Bool) (R : ℝ) (q Q p : ℂ) (y : AdditiveBBoundedPoint S) (v : ℂ) :
    driftChargeCoeff T K upper R q Q p y 0 v = 0 := by
  rw [driftChargeCoeff_eq]
  simp

@[simp]
theorem driftRecursionCoeff_zero {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K : ℕ) (upper : Bool) (R : ℝ) (q Q p : ℂ) (y : AdditiveBBoundedPoint S) (H : ℂ) (l : ℕ) :
    driftRecursionCoeff T K upper R q Q p y H 0 l = 0 := by
  unfold driftRecursionCoeff
  have h0 : (fun v => driftChargeCoeff T K upper R q Q p y 0 v) = fun _ => 0 := by
    ext v; exact driftChargeCoeff_zero T K upper R q Q p y v
  rw [h0]
  have hid0 : iteratedDeriv l (fun _ : ℂ => (0 : ℂ)) H = 0 := by
    have := iteratedDeriv_const_mul_field (n := l) (x := H) (0 : ℂ) (fun _ : ℂ => (1 : ℂ))
    simpa only [zero_mul] using this
  rw [hid0, zero_div]

private lemma iteratedDeriv_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (l : ℕ) (H : ℂ) (hF : ∀ i ∈ s, ContDiffAt ℂ l (F i) H) :
    iteratedDeriv l (fun v => ∑ i ∈ s, F i v) H = ∑ i ∈ s, iteratedDeriv l (F i) H := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have := iteratedDeriv_const_mul_field (n := l) (x := H) (0 : ℂ) (fun _ : ℂ => (1 : ℂ))
      simpa only [zero_mul] using this
  | @insert i₀ s hi₀ ih =>
      have hc0 : ContDiffAt ℂ l (F i₀) H := hF i₀ (Finset.mem_insert_self i₀ s)
      have hcs : ContDiffAt ℂ l (fun v => ∑ i ∈ s, F i v) H :=
        ContDiffAt.sum fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have hfun : (fun v => ∑ i ∈ insert i₀ s, F i v) =
          fun v => F i₀ v + ∑ i ∈ s, F i v := by
        ext v; exact Finset.sum_insert hi₀
      rw [hfun, iteratedDeriv_fun_add hc0 hcs,
        ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hi₀]

/-- Explicit expansion of `driftRecursionCoeff` into balanced drift entries `T.entry`. -/
theorem driftRecursionCoeff_eq {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K : ℕ) (upper : Bool) {R : ℝ} {q Q p : ℂ} {y : AdditiveBBoundedPoint S} {H : ℂ}
    (hq_th : T.geometry.threshold < ‖q‖) (h4qR : 4 * ‖q‖ < 16 * R)
    (hdom : passagePointB S q Q p y H ∈ additiveBParameterDomain T.geometry S
      T.profileRadius T.parameterRadius T.stateRadius upper ‖q‖ (16 * R))
    {j : ℕ} (hj : 1 ≤ j) (l : ℕ) :
    driftRecursionCoeff T K upper R q Q p y H j l =
      ∑ m ∈ (dummyLeftIndices S K).filter (fun m => (∑ i, S.left.weight i * m i) = j),
        ∑ n' ∈ (dummyRightIndices S K).filter (fun n' => (∑ i, S.right.weight i * n' i) = j),
          (T.entry ⟨false, Fin.append m n', l⟩ upper ‖q‖ (16 * R) (passagePointB S q Q p y H) /
            (l.factorial : ℂ)) *
            fastMonomial (outerLeftProfilesB S q p y.2.2.1 1) m *
            fastMonomial (outerRightProfilesB S Q p y.2.2.2.1) n' := by
  unfold driftRecursionCoeff
  have hj0 : j ≠ 0 := by omega
  have hfun : (fun v => driftChargeCoeff T K upper R q Q p y j v) =
      fun v => ∑ m ∈ (dummyLeftIndices S K).filter (fun m => (∑ i, S.left.weight i * m i) = j),
        ∑ n' ∈ (dummyRightIndices S K).filter (fun n' => (∑ i, S.right.weight i * n' i) = j),
          T.driftCoefficient upper ‖q‖ (16 * R) (Fin.append m n') (passagePointB S q Q p y v) *
            (fastMonomial (outerLeftProfilesB S q p y.2.2.1 1) m *
              fastMonomial (outerRightProfilesB S Q p y.2.2.2.1) n') := by
    ext v
    rw [driftChargeCoeff_eq]
    simp only [hj0, ite_false]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n' _ => by ring
  rw [hfun]
  have han_pt : ∀ μ : AdditiveFastIndex S,
      AnalyticAt ℂ (fun v => T.driftCoefficient upper ‖q‖ (16 * R) μ (passagePointB S q Q p y v))
        H := by
    intro μ
    have hmap : AnalyticAt ℂ (fun v : ℂ => passagePointB S q Q p y v) H := by
      unfold passagePointB
      exact analyticAt_const.prod analyticAt_id
    exact (T.drift_analytic upper ‖q‖ (16 * R) μ hq_th h4qR _ hdom).comp hmap
  have hcd_term : ∀ (m : Fin S.left.count → ℕ) (n' : Fin S.right.count → ℕ),
      ContDiffAt ℂ l (fun v =>
        T.driftCoefficient upper ‖q‖ (16 * R) (Fin.append m n') (passagePointB S q Q p y v) *
          (fastMonomial (outerLeftProfilesB S q p y.2.2.1 1) m *
            fastMonomial (outerRightProfilesB S Q p y.2.2.2.1) n')) H := fun m n' =>
    ((han_pt (Fin.append m n')).contDiffAt).mul contDiffAt_const
  rw [iteratedDeriv_finset_sum _ _ l H (fun m _ =>
    ContDiffAt.sum fun n' _ => hcd_term m n'), Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [iteratedDeriv_finset_sum _ _ l H (fun n' _ => hcd_term m n'), Finset.sum_div]
  refine Finset.sum_congr rfl fun n' _ => ?_
  rw [iteratedDeriv_mul_const_field]
  have hentry : iteratedDeriv l
      (fun v => T.driftCoefficient upper ‖q‖ (16 * R) (Fin.append m n')
        (passagePointB S q Q p y v)) H =
      T.entry ⟨false, Fin.append m n', l⟩ upper ‖q‖ (16 * R) (passagePointB S q Q p y H) := by
    rfl
  rw [hentry]
  ring

/-! ### 4. Explicit formulas for `innerChargeCoeff` and `outerChargeCoeff` -/

/-- Explicit evaluation of `innerChargeCoeff` for `j ≤ K`: the `leftTail` sum cancels the double
truncation sum, leaving only the `rightTail` sum over `n'` of right charge `j`. -/
theorem innerChargeCoeff_eq {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K : ℕ) (upper : Bool) {R : ℝ} {q Q : ℂ} {y : AdditiveBBoundedPoint S} {v : ℂ}
    (hq_th : T.geometry.threshold < ‖q‖) (h4qR : 4 * ‖q‖ < 16 * R)
    (hdom : passagePointB S q Q q y v ∈ additiveBParameterDomain T.geometry S
      T.profileRadius T.parameterRadius T.stateRadius upper ‖q‖ (16 * R))
    (_hE : ‖y.2.2.1‖ < T.fastRadius)
    (hH_ball : ∀ P ∈ Metric.ball (0 : ℂ) (2 * dummyRadius T K Q),
      ‖innerRightProfilesB S q Q y.2.2.2.1 P‖ < T.fastRadius)
    {j : ℕ} (hj : j ≤ K) :
    innerChargeCoeff T K upper R q Q y j v =
      ∑ n' ∈ (dummyRightIndices S K).filter (fun n' => (∑ i, S.right.weight i * n' i) = j),
        T.rightTail true n' upper ‖q‖ (16 * R) (passagePointB S q Q q y v) y.2.2.1 *
          fastMonomial (innerRightProfilesB S q Q y.2.2.2.1 1) n' := by
  let ρ := dummyRadius T K Q
  have hρ : 0 < ρ := dummyRadius_pos T K Q
  let x_in := passagePointB S q Q q y v
  let H_base := innerRightProfilesB S q Q y.2.2.2.1 1
  have hH_an : ∀ U : Set ℂ, AnalyticOnNhd ℂ (innerRightProfilesB S q Q y.2.2.2.1) U := by
    intro U x _
    rw [analyticAt_pi_iff]
    intro i
    have hfun : (fun P : ℂ => innerRightProfilesB S q Q y.2.2.2.1 P i) =
        fun P => H_base i * P ^ S.right.weight i := by
      ext P; simp [H_base, innerRightProfilesB]
    rw [hfun]
    exact analyticAt_const.mul (analyticAt_id.pow _)
  have hleft_an : ∀ m : Fin S.left.count → ℕ,
      AnalyticOnNhd ℂ (fun P => T.leftTail true m upper ‖q‖ (16 * R) x_in
        (innerRightProfilesB S q Q y.2.2.2.1 P)) (Metric.ball (0 : ℂ) (2 * ρ)) := by
    intro m
    refine (T.left_tail_analytic true m upper ‖q‖ (16 * R) hq_th h4qR).comp
      (analyticOnNhd_const.prod (hH_an _)) ?_
    intro P hP
    exact ⟨hdom, hH_ball P hP⟩
  have hcancel_m : ∀ m ∈ dummyLeftIndices S K,
      cauchyTaylorCoeff ρ (fun P =>
        (T.leftTail true m upper ‖q‖ (16 * R) x_in (innerRightProfilesB S q Q y.2.2.2.1 P) -
          ∑ n' ∈ dummyRightIndices S K,
            T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_in *
              fastMonomial (innerRightProfilesB S q Q y.2.2.2.1 P) n') *
          fastMonomial y.2.2.1 m) j = 0 := by
    intro m _
    rw [cauchyTaylorCoeff_mul_const]
    have hρ_mem : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) (2 * ρ) := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
      linarith
    have hprof_ρ : ‖(fun i => H_base i * (ρ : ℂ) ^ S.right.weight i :
        ComplexSpace S.right.count)‖ ≤ T.fastRadius := by
      rw [← innerRightProfilesB_eq_mul_pow]
      exact (hH_ball (ρ : ℂ) hρ_mem).le
    have hmaj : ∀ n', ‖T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_in‖ ≤
        T.majorant m n' := by
      intro n'
      linarith [T.majorizes upper ‖q‖ (16 * R) m n' x_in hq_th h4qR hdom,
        norm_nonneg (T.driftCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_in)]
    have hsum_P : ∀ P : ℂ, ‖P‖ ≤ ρ →
        HasSum (fun n' => T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_in *
          fastMonomial (fun i => H_base i * P ^ S.right.weight i) n')
          (T.leftTail true m upper ‖q‖ (16 * R) x_in (innerRightProfilesB S q Q y.2.2.2.1 P)) := by
      intro P hP
      have hP_mem : P ∈ Metric.ball (0 : ℂ) (2 * ρ) := by
        rw [Metric.mem_ball, dist_zero_right]; linarith
      dsimp only [H_base]
      simp only [← innerRightProfilesB_eq_mul_pow]
      simpa only [ite_true] using
        T.left_tail_sum true m upper ‖q‖ (16 * R) x_in
          (innerRightProfilesB S q Q y.2.2.2.1 P) hq_th h4qR hdom (hH_ball P hP_mem)
    have hzero := cauchyTaylorCoeff_tail_sub_trunc_eq_zero hρ T.fastRadius_positive H_base
      S.right.weight S.right.positive hprof_ρ
      (fun n' => T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_in)
      (T.majorant m) (T.majorant_nonnegative m) hmaj (T.rows_summable m)
      (hleft_an m) hsum_P K hj
    have hfun_eq : (fun P =>
        T.leftTail true m upper ‖q‖ (16 * R) x_in (innerRightProfilesB S q Q y.2.2.2.1 P) -
          ∑ n' ∈ dummyRightIndices S K,
            T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_in *
              fastMonomial (innerRightProfilesB S q Q y.2.2.2.1 P) n') =
        fun P =>
          T.leftTail true m upper ‖q‖ (16 * R) x_in (innerRightProfilesB S q Q y.2.2.2.1 P) -
            ∑ n' ∈ dummyRightIndices S K,
              T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_in *
                fastMonomial (fun i => H_base i * P ^ S.right.weight i) n' := by
      ext P
      dsimp only [H_base]
      simp only [← innerRightProfilesB_eq_mul_pow]
    rw [hfun_eq]
    dsimp only [dummyRightIndices]
    rw [hzero, zero_mul]
  unfold innerChargeCoeff innerTransformB retainedTransform
  have hsplit : (fun P : ℂ =>
      (∑ m ∈ dummyLeftIndices S K,
        T.leftTail true m upper ‖q‖ (16 * R) x_in (innerRightProfilesB S q Q y.2.2.2.1 P) *
          fastMonomial y.2.2.1 m) +
      (∑ n' ∈ dummyRightIndices S K,
        T.rightTail true n' upper ‖q‖ (16 * R) x_in y.2.2.1 *
          fastMonomial (innerRightProfilesB S q Q y.2.2.2.1 P) n') -
      ∑ m ∈ dummyLeftIndices S K, ∑ n' ∈ dummyRightIndices S K,
        T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_in *
          fastMonomial y.2.2.1 m * fastMonomial (innerRightProfilesB S q Q y.2.2.2.1 P) n') =
      fun P =>
        (∑ m ∈ dummyLeftIndices S K,
          (T.leftTail true m upper ‖q‖ (16 * R) x_in (innerRightProfilesB S q Q y.2.2.2.1 P) -
            ∑ n' ∈ dummyRightIndices S K,
              T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_in *
                fastMonomial (innerRightProfilesB S q Q y.2.2.2.1 P) n') *
            fastMonomial y.2.2.1 m) +
        ∑ n' ∈ dummyRightIndices S K,
          (T.rightTail true n' upper ‖q‖ (16 * R) x_in y.2.2.1 * fastMonomial H_base n') *
            P ^ (∑ i, S.right.weight i * n' i) := by
    ext P
    have h1 : ∑ m ∈ dummyLeftIndices S K,
        (T.leftTail true m upper ‖q‖ (16 * R) x_in (innerRightProfilesB S q Q y.2.2.2.1 P) -
          ∑ n' ∈ dummyRightIndices S K,
            T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_in *
              fastMonomial (innerRightProfilesB S q Q y.2.2.2.1 P) n') *
          fastMonomial y.2.2.1 m =
        (∑ m ∈ dummyLeftIndices S K,
          T.leftTail true m upper ‖q‖ (16 * R) x_in (innerRightProfilesB S q Q y.2.2.2.1 P) *
            fastMonomial y.2.2.1 m) -
        ∑ m ∈ dummyLeftIndices S K, ∑ n' ∈ dummyRightIndices S K,
          T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_in *
            fastMonomial y.2.2.1 m * fastMonomial (innerRightProfilesB S q Q y.2.2.2.1 P) n' := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [sub_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun n' _ => by ring
    have h2 : ∑ n' ∈ dummyRightIndices S K,
        T.rightTail true n' upper ‖q‖ (16 * R) x_in y.2.2.1 *
          fastMonomial (innerRightProfilesB S q Q y.2.2.2.1 P) n' =
        ∑ n' ∈ dummyRightIndices S K,
          (T.rightTail true n' upper ‖q‖ (16 * R) x_in y.2.2.1 * fastMonomial H_base n') *
            P ^ (∑ i, S.right.weight i * n' i) := by
      refine Finset.sum_congr rfl fun n' _ => ?_
      rw [innerRightProfilesB_eq_mul_pow, fastMonomial_weighted_pow]
      dsimp [H_base]; ring
    rw [h1, h2]
    ring
  have hsphere_sub : Metric.sphere (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) (2 * ρ) := by
    intro w hw
    have hwnorm : ‖w‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    rw [Metric.mem_ball, dist_zero_right, hwnorm]; linarith
  have hc_term1 : ∀ m ∈ dummyLeftIndices S K, ContinuousOn (fun P : ℂ =>
      (T.leftTail true m upper ‖q‖ (16 * R) x_in (innerRightProfilesB S q Q y.2.2.2.1 P) -
        ∑ n' ∈ dummyRightIndices S K,
          T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_in *
            fastMonomial (innerRightProfilesB S q Q y.2.2.2.1 P) n') *
        fastMonomial y.2.2.1 m) (Metric.sphere (0 : ℂ) ρ) := by
    intro m _
    refine (((hleft_an m).continuousOn.mono hsphere_sub).sub ?_).mul continuousOn_const
    refine continuousOn_finsetSum _ fun n' _ => continuousOn_const.mul ?_
    have heq : (fun P : ℂ => fastMonomial (innerRightProfilesB S q Q y.2.2.2.1 P) n') =
        fun P => fastMonomial H_base n' * P ^ (∑ i, S.right.weight i * n' i) := by
      ext P; rw [innerRightProfilesB_eq_mul_pow, fastMonomial_weighted_pow]
    rw [heq]
    exact continuousOn_const.mul (continuousOn_id.pow _)
  have hc_term2 : ∀ n' ∈ dummyRightIndices S K, ContinuousOn (fun P : ℂ =>
      (T.rightTail true n' upper ‖q‖ (16 * R) x_in y.2.2.1 * fastMonomial H_base n') *
        P ^ (∑ i, S.right.weight i * n' i)) (Metric.sphere (0 : ℂ) ρ) :=
    fun _ _ => continuousOn_const.mul (continuousOn_id.pow _)
  have hc_sum1 : ContinuousOn (fun P : ℂ => ∑ m ∈ dummyLeftIndices S K,
      (T.leftTail true m upper ‖q‖ (16 * R) x_in (innerRightProfilesB S q Q y.2.2.2.1 P) -
        ∑ n' ∈ dummyRightIndices S K,
          T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_in *
            fastMonomial (innerRightProfilesB S q Q y.2.2.2.1 P) n') *
        fastMonomial y.2.2.1 m) (Metric.sphere (0 : ℂ) ρ) :=
    continuousOn_finsetSum _ hc_term1
  have hc_sum2 : ContinuousOn (fun P : ℂ => ∑ n' ∈ dummyRightIndices S K,
      (T.rightTail true n' upper ‖q‖ (16 * R) x_in y.2.2.1 * fastMonomial H_base n') *
        P ^ (∑ i, S.right.weight i * n' i)) (Metric.sphere (0 : ℂ) ρ) :=
    continuousOn_finsetSum _ hc_term2
  change cauchyTaylorCoeff ρ _ j = _
  rw [hsplit, cauchyTaylorCoeff_add hρ hc_sum1 hc_sum2,
    cauchyTaylorCoeff_finset_sum hρ _ _ hc_term1,
    Finset.sum_eq_zero hcancel_m, zero_add,
    cauchyTaylorCoeff_finset_sum hρ _ _ hc_term2]
  have hmon : ∀ n' ∈ dummyRightIndices S K,
      cauchyTaylorCoeff ρ
        (fun P => (T.rightTail true n' upper ‖q‖ (16 * R) x_in y.2.2.1 * fastMonomial H_base n') *
          P ^ (∑ i, S.right.weight i * n' i)) j =
      if (∑ i, S.right.weight i * n' i) = j then
        T.rightTail true n' upper ‖q‖ (16 * R) x_in y.2.2.1 * fastMonomial H_base n'
      else 0 := fun n' _ => cauchyTaylorCoeff_monomial hρ _ _ j
  rw [Finset.sum_congr rfl hmon, ← Finset.sum_filter]

/-- At `j = 0`, `innerChargeCoeff` is the pure-left transformation `T.rightTail true 0`. -/
theorem innerChargeCoeff_zero_eq {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K : ℕ) (upper : Bool) {R : ℝ} {q Q : ℂ} {y : AdditiveBBoundedPoint S} {v : ℂ}
    (hq_th : T.geometry.threshold < ‖q‖) (h4qR : 4 * ‖q‖ < 16 * R)
    (hdom : passagePointB S q Q q y v ∈ additiveBParameterDomain T.geometry S
      T.profileRadius T.parameterRadius T.stateRadius upper ‖q‖ (16 * R))
    (hE : ‖y.2.2.1‖ < T.fastRadius)
    (hH_ball : ∀ P ∈ Metric.ball (0 : ℂ) (2 * dummyRadius T K Q),
      ‖innerRightProfilesB S q Q y.2.2.2.1 P‖ < T.fastRadius) :
    innerChargeCoeff T K upper R q Q y 0 v =
      T.rightTail true 0 upper ‖q‖ (16 * R) (passagePointB S q Q q y v) y.2.2.1 := by
  rw [innerChargeCoeff_eq T K upper hq_th h4qR hdom hE hH_ball (Nat.zero_le K)]
  have hfilter : (dummyRightIndices S K).filter (fun n' => (∑ i, S.right.weight i * n' i) = 0) =
      {0} := by
    ext n'
    rw [Finset.mem_filter, Finset.mem_singleton, mem_dummyRightIndices_iff]
    constructor
    · rintro ⟨_, h0⟩
      funext i
      have hi : n' i ≤ ∑ l, S.right.weight l * n' l := by
        calc n' i = 1 * n' i := (one_mul _).symm
          _ ≤ S.right.weight i * n' i := Nat.mul_le_mul_right _ (S.right.positive i)
          _ ≤ ∑ l, S.right.weight l * n' l :=
              Finset.single_le_sum (f := fun l => S.right.weight l * n' l)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact Nat.eq_zero_of_le_zero (hi.trans h0.le)
    · rintro rfl
      simp
  rw [hfilter, Finset.sum_singleton]
  have hmon0 : fastMonomial (innerRightProfilesB S q Q y.2.2.2.1 1) 0 = 1 := by
    unfold fastMonomial; simp
  rw [hmon0, mul_one]

/-- Explicit state Taylor expansion of `innerChargeCoeff` for `j ≤ K`. -/
theorem stateTaylorCoeff_innerChargeCoeff_eq {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool)
    {R : ℝ} {q Q : ℂ} {y : AdditiveBBoundedPoint S} {H : ℂ}
    (hq_th : T.geometry.threshold < ‖q‖) (h4qR : 4 * ‖q‖ < 16 * R)
    (hdom_nhd : ∀ᶠ v in nhds H, passagePointB S q Q q y v ∈ additiveBParameterDomain T.geometry S
      T.profileRadius T.parameterRadius T.stateRadius upper ‖q‖ (16 * R))
    (hE : ‖y.2.2.1‖ < T.fastRadius)
    (hH_ball : ∀ P ∈ Metric.ball (0 : ℂ) (2 * dummyRadius T K Q),
      ‖innerRightProfilesB S q Q y.2.2.2.1 P‖ < T.fastRadius)
    {j : ℕ} (hj : j ≤ K) (l : ℕ) :
    stateTaylorCoeff (innerChargeCoeff T K upper R q Q y) H j l =
      ∑ n' ∈ (dummyRightIndices S K).filter (fun n' => (∑ i, S.right.weight i * n' i) = j),
        (iteratedDeriv l (fun v => T.rightTail true n' upper ‖q‖ (16 * R)
          (passagePointB S q Q q y v) y.2.2.1) H / (l.factorial : ℂ)) *
          fastMonomial (innerRightProfilesB S q Q y.2.2.2.1 1) n' := by
  unfold stateTaylorCoeff
  have hdom_H : passagePointB S q Q q y H ∈ additiveBParameterDomain T.geometry S
      T.profileRadius T.parameterRadius T.stateRadius upper ‖q‖ (16 * R) :=
    hdom_nhd.self_of_nhds
  have hev : (fun v => innerChargeCoeff T K upper R q Q y j v) =ᶠ[nhds H]
      fun v => ∑ n' ∈ (dummyRightIndices S K).filter (fun n' => (∑ i, S.right.weight i * n' i) = j),
        T.rightTail true n' upper ‖q‖ (16 * R) (passagePointB S q Q q y v) y.2.2.1 *
          fastMonomial (innerRightProfilesB S q Q y.2.2.2.1 1) n' :=
    hdom_nhd.mono fun v hv => innerChargeCoeff_eq T K upper hq_th h4qR hv hE hH_ball hj
  rw [hev.iteratedDeriv l |>.self_of_nhds]
  have hcd : ∀ n' : Fin S.right.count → ℕ,
      ContDiffAt ℂ l (fun v =>
        T.rightTail true n' upper ‖q‖ (16 * R) (passagePointB S q Q q y v) y.2.2.1 *
          fastMonomial (innerRightProfilesB S q Q y.2.2.2.1 1) n') H := by
    intro n'
    have hpt : AnalyticAt ℂ (fun v : ℂ => passagePointB S q Q q y v) H := by
      unfold passagePointB; exact analyticAt_const.prod analyticAt_id
    have hmap : AnalyticAt ℂ (fun v : ℂ => (passagePointB S q Q q y v, y.2.2.1)) H :=
      hpt.prod analyticAt_const
    have han : AnalyticAt ℂ
        (fun v : ℂ => T.rightTail true n' upper ‖q‖ (16 * R) (passagePointB S q Q q y v) y.2.2.1)
        H :=
      AnalyticAt.comp
        (f := fun v : ℂ => (passagePointB S q Q q y v, y.2.2.1))
        (T.right_tail_analytic true n' upper ‖q‖ (16 * R) hq_th h4qR
          (passagePointB S q Q q y H, y.2.2.1) ⟨hdom_H, hE⟩) hmap
    exact han.contDiffAt.mul contDiffAt_const
  rw [iteratedDeriv_finset_sum _ _ l H (fun n' _ => hcd n'), Finset.sum_div]
  refine Finset.sum_congr rfl fun n' _ => ?_
  rw [iteratedDeriv_mul_const_field]
  ring

/-- Explicit evaluation of `outerChargeCoeff` for `j ≤ K`: the `rightTail` sum cancels the double
truncation sum, leaving only the `leftTail` sum over `m` of left charge `j`. -/
theorem outerChargeCoeff_eq {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K : ℕ) (upper : Bool) {R : ℝ} {q Q : ℂ} {y : AdditiveBBoundedPoint S} {v : ℂ}
    (hq_th : T.geometry.threshold < ‖q‖) (h4qR : 4 * ‖q‖ < 16 * R)
    (hdom : passagePointB S q Q (Hilbert16.AdditiveA.inverseAction (q, y.1, Q)) y v ∈
      additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
        upper ‖q‖ (16 * R))
    (hE_ball : ∀ P ∈ Metric.ball (0 : ℂ) (2 * dummyRadius T K Q),
      ‖outerLeftProfilesB S q (Hilbert16.AdditiveA.inverseAction (q, y.1, Q)) y.2.2.1 P‖ <
        T.fastRadius)
    (_hH : ‖outerRightProfilesB S Q (Hilbert16.AdditiveA.inverseAction (q, y.1, Q)) y.2.2.2.1‖ <
      T.fastRadius)
    {j : ℕ} (hj : j ≤ K) :
    let W := Hilbert16.AdditiveA.inverseAction (q, y.1, Q)
    outerChargeCoeff T K upper R q Q y j v =
      ∑ m ∈ (dummyLeftIndices S K).filter (fun m => (∑ i, S.left.weight i * m i) = j),
        T.leftTail true m upper ‖q‖ (16 * R) (passagePointB S q Q W y v)
          (outerRightProfilesB S Q W y.2.2.2.1) *
          fastMonomial (outerLeftProfilesB S q W y.2.2.1 1) m := by
  intro W
  let ρ := dummyRadius T K Q
  have hρ : 0 < ρ := dummyRadius_pos T K Q
  let x_out := passagePointB S q Q W y v
  let E_base := outerLeftProfilesB S q W y.2.2.1 1
  let H_out := outerRightProfilesB S Q W y.2.2.2.1
  have hE_an : ∀ U : Set ℂ, AnalyticOnNhd ℂ (outerLeftProfilesB S q W y.2.2.1) U := by
    intro U x _
    rw [analyticAt_pi_iff]
    intro i
    have hfun : (fun P : ℂ => outerLeftProfilesB S q W y.2.2.1 P i) =
        fun P => E_base i * P ^ S.left.weight i := by
      ext P; simp [E_base, outerLeftProfilesB]
    rw [hfun]
    exact analyticAt_const.mul (analyticAt_id.pow _)
  have hright_an : ∀ n' : Fin S.right.count → ℕ,
      AnalyticOnNhd ℂ (fun P => T.rightTail true n' upper ‖q‖ (16 * R) x_out
        (outerLeftProfilesB S q W y.2.2.1 P)) (Metric.ball (0 : ℂ) (2 * ρ)) := by
    intro n'
    refine (T.right_tail_analytic true n' upper ‖q‖ (16 * R) hq_th h4qR).comp
      (analyticOnNhd_const.prod (hE_an _)) ?_
    intro P hP
    exact ⟨hdom, hE_ball P hP⟩
  have hcancel_n : ∀ n' ∈ dummyRightIndices S K,
      cauchyTaylorCoeff ρ (fun P =>
        (T.rightTail true n' upper ‖q‖ (16 * R) x_out (outerLeftProfilesB S q W y.2.2.1 P) -
          ∑ m ∈ dummyLeftIndices S K,
            T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_out *
              fastMonomial (outerLeftProfilesB S q W y.2.2.1 P) m) *
          fastMonomial H_out n') j = 0 := by
    intro n' _
    rw [cauchyTaylorCoeff_mul_const]
    have hρ_mem : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) (2 * ρ) := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
      linarith
    have hprof_ρ : ‖(fun i => E_base i * (ρ : ℂ) ^ S.left.weight i :
        ComplexSpace S.left.count)‖ ≤ T.fastRadius := by
      rw [← outerLeftProfilesB_eq_mul_pow]
      exact (hE_ball (ρ : ℂ) hρ_mem).le
    have hmaj : ∀ m, ‖T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_out‖ ≤
        T.majorant m n' := by
      intro m
      linarith [T.majorizes upper ‖q‖ (16 * R) m n' x_out hq_th h4qR hdom,
        norm_nonneg (T.driftCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_out)]
    have hsum_P : ∀ P : ℂ, ‖P‖ ≤ ρ →
        HasSum (fun m => T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_out *
          fastMonomial (fun i => E_base i * P ^ S.left.weight i) m)
          (T.rightTail true n' upper ‖q‖ (16 * R) x_out (outerLeftProfilesB S q W y.2.2.1 P)) := by
      intro P hP
      have hP_mem : P ∈ Metric.ball (0 : ℂ) (2 * ρ) := by
        rw [Metric.mem_ball, dist_zero_right]; linarith
      dsimp only [E_base]
      simp only [← outerLeftProfilesB_eq_mul_pow]
      simpa only [ite_true] using
        T.right_tail_sum true n' upper ‖q‖ (16 * R) x_out
          (outerLeftProfilesB S q W y.2.2.1 P) hq_th h4qR hdom (hE_ball P hP_mem)
    have hzero := cauchyTaylorCoeff_tail_sub_trunc_eq_zero hρ T.fastRadius_positive E_base
      S.left.weight S.left.positive hprof_ρ
      (fun m => T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_out)
      (fun m => T.majorant m n') (fun m => T.majorant_nonnegative m n') hmaj
      (T.columns_summable n') (hright_an n') hsum_P K hj
    have hfun_eq : (fun P =>
        T.rightTail true n' upper ‖q‖ (16 * R) x_out (outerLeftProfilesB S q W y.2.2.1 P) -
          ∑ m ∈ dummyLeftIndices S K,
            T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_out *
              fastMonomial (outerLeftProfilesB S q W y.2.2.1 P) m) =
        fun P =>
          T.rightTail true n' upper ‖q‖ (16 * R) x_out (outerLeftProfilesB S q W y.2.2.1 P) -
            ∑ m ∈ dummyLeftIndices S K,
              T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_out *
                fastMonomial (fun i => E_base i * P ^ S.left.weight i) m := by
      ext P
      dsimp only [E_base]
      simp only [← outerLeftProfilesB_eq_mul_pow]
    rw [hfun_eq]
    dsimp only [dummyLeftIndices]
    rw [hzero, zero_mul]
  unfold outerChargeCoeff outerTransformB retainedTransform
  have hsplit : (fun P : ℂ =>
      (∑ m ∈ dummyLeftIndices S K,
        T.leftTail true m upper ‖q‖ (16 * R) x_out H_out *
          fastMonomial (outerLeftProfilesB S q W y.2.2.1 P) m) +
      (∑ n' ∈ dummyRightIndices S K,
        T.rightTail true n' upper ‖q‖ (16 * R) x_out (outerLeftProfilesB S q W y.2.2.1 P) *
          fastMonomial H_out n') -
      ∑ m ∈ dummyLeftIndices S K, ∑ n' ∈ dummyRightIndices S K,
        T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_out *
          fastMonomial (outerLeftProfilesB S q W y.2.2.1 P) m * fastMonomial H_out n') =
      fun P =>
        (∑ m ∈ dummyLeftIndices S K,
          (T.leftTail true m upper ‖q‖ (16 * R) x_out H_out * fastMonomial E_base m) *
            P ^ (∑ i, S.left.weight i * m i)) +
        ∑ n' ∈ dummyRightIndices S K,
          (T.rightTail true n' upper ‖q‖ (16 * R) x_out (outerLeftProfilesB S q W y.2.2.1 P) -
            ∑ m ∈ dummyLeftIndices S K,
              T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_out *
                fastMonomial (outerLeftProfilesB S q W y.2.2.1 P) m) *
            fastMonomial H_out n' := by
    ext P
    have h1 : ∑ m ∈ dummyLeftIndices S K,
        T.leftTail true m upper ‖q‖ (16 * R) x_out H_out *
          fastMonomial (outerLeftProfilesB S q W y.2.2.1 P) m =
        ∑ m ∈ dummyLeftIndices S K,
          (T.leftTail true m upper ‖q‖ (16 * R) x_out H_out * fastMonomial E_base m) *
            P ^ (∑ i, S.left.weight i * m i) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [outerLeftProfilesB_eq_mul_pow, fastMonomial_weighted_pow]
      dsimp [E_base]; ring
    have h2 : ∑ n' ∈ dummyRightIndices S K,
        (T.rightTail true n' upper ‖q‖ (16 * R) x_out (outerLeftProfilesB S q W y.2.2.1 P) -
          ∑ m ∈ dummyLeftIndices S K,
            T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_out *
              fastMonomial (outerLeftProfilesB S q W y.2.2.1 P) m) *
          fastMonomial H_out n' =
        (∑ n' ∈ dummyRightIndices S K,
          T.rightTail true n' upper ‖q‖ (16 * R) x_out (outerLeftProfilesB S q W y.2.2.1 P) *
            fastMonomial H_out n') -
        ∑ m ∈ dummyLeftIndices S K, ∑ n' ∈ dummyRightIndices S K,
          T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_out *
            fastMonomial (outerLeftProfilesB S q W y.2.2.1 P) m * fastMonomial H_out n' := by
      rw [Finset.sum_comm (s := dummyLeftIndices S K), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n' _ => ?_
      rw [sub_mul, Finset.sum_mul]
    rw [h1, h2]
    ring
  have hsphere_sub : Metric.sphere (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) (2 * ρ) := by
    intro w hw
    have hwnorm : ‖w‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    rw [Metric.mem_ball, dist_zero_right, hwnorm]; linarith
  have hc_term2 : ∀ n' ∈ dummyRightIndices S K, ContinuousOn (fun P : ℂ =>
      (T.rightTail true n' upper ‖q‖ (16 * R) x_out (outerLeftProfilesB S q W y.2.2.1 P) -
        ∑ m ∈ dummyLeftIndices S K,
          T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_out *
            fastMonomial (outerLeftProfilesB S q W y.2.2.1 P) m) *
        fastMonomial H_out n') (Metric.sphere (0 : ℂ) ρ) := by
    intro n' _
    refine (((hright_an n').continuousOn.mono hsphere_sub).sub ?_).mul continuousOn_const
    refine continuousOn_finsetSum _ fun m _ => continuousOn_const.mul ?_
    have heq : (fun P : ℂ => fastMonomial (outerLeftProfilesB S q W y.2.2.1 P) m) =
        fun P => fastMonomial E_base m * P ^ (∑ i, S.left.weight i * m i) := by
      ext P; rw [outerLeftProfilesB_eq_mul_pow, fastMonomial_weighted_pow]
    rw [heq]
    exact continuousOn_const.mul (continuousOn_id.pow _)
  have hc_term1 : ∀ m ∈ dummyLeftIndices S K, ContinuousOn (fun P : ℂ =>
      (T.leftTail true m upper ‖q‖ (16 * R) x_out H_out * fastMonomial E_base m) *
        P ^ (∑ i, S.left.weight i * m i)) (Metric.sphere (0 : ℂ) ρ) :=
    fun _ _ => continuousOn_const.mul (continuousOn_id.pow _)
  have hc_sum1 : ContinuousOn (fun P : ℂ => ∑ m ∈ dummyLeftIndices S K,
      (T.leftTail true m upper ‖q‖ (16 * R) x_out H_out * fastMonomial E_base m) *
        P ^ (∑ i, S.left.weight i * m i)) (Metric.sphere (0 : ℂ) ρ) :=
    continuousOn_finsetSum _ hc_term1
  have hc_sum2 : ContinuousOn (fun P : ℂ => ∑ n' ∈ dummyRightIndices S K,
      (T.rightTail true n' upper ‖q‖ (16 * R) x_out (outerLeftProfilesB S q W y.2.2.1 P) -
        ∑ m ∈ dummyLeftIndices S K,
          T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n') x_out *
            fastMonomial (outerLeftProfilesB S q W y.2.2.1 P) m) *
        fastMonomial H_out n') (Metric.sphere (0 : ℂ) ρ) :=
    continuousOn_finsetSum _ hc_term2
  change cauchyTaylorCoeff ρ _ j = _
  rw [hsplit, cauchyTaylorCoeff_add hρ hc_sum1 hc_sum2,
    cauchyTaylorCoeff_finset_sum hρ _ _ hc_term2,
    Finset.sum_eq_zero hcancel_n, add_zero,
    cauchyTaylorCoeff_finset_sum hρ _ _ hc_term1]
  have hmon : ∀ m ∈ dummyLeftIndices S K,
      cauchyTaylorCoeff ρ
        (fun P => (T.leftTail true m upper ‖q‖ (16 * R) x_out H_out * fastMonomial E_base m) *
          P ^ (∑ i, S.left.weight i * m i)) j =
      if (∑ i, S.left.weight i * m i) = j then
        T.leftTail true m upper ‖q‖ (16 * R) x_out H_out * fastMonomial E_base m
      else 0 := fun m _ => cauchyTaylorCoeff_monomial hρ _ _ j
  rw [Finset.sum_congr rfl hmon, ← Finset.sum_filter]

/-- Explicit state Taylor expansion of `outerChargeCoeff` for `j ≤ K`. -/
theorem stateTaylorCoeff_outerChargeCoeff_eq {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool)
    {R : ℝ} {q Q : ℂ} {y : AdditiveBBoundedPoint S} {H : ℂ}
    (hq_th : T.geometry.threshold < ‖q‖) (h4qR : 4 * ‖q‖ < 16 * R)
    (hdom_nhd : ∀ᶠ v in nhds H,
      passagePointB S q Q (Hilbert16.AdditiveA.inverseAction (q, y.1, Q)) y v ∈
        additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
          upper ‖q‖ (16 * R))
    (hE_ball : ∀ P ∈ Metric.ball (0 : ℂ) (2 * dummyRadius T K Q),
      ‖outerLeftProfilesB S q (Hilbert16.AdditiveA.inverseAction (q, y.1, Q)) y.2.2.1 P‖ <
        T.fastRadius)
    (hH : ‖outerRightProfilesB S Q (Hilbert16.AdditiveA.inverseAction (q, y.1, Q)) y.2.2.2.1‖ <
      T.fastRadius)
    {j : ℕ} (hj : j ≤ K) (l : ℕ) :
    let W := Hilbert16.AdditiveA.inverseAction (q, y.1, Q)
    stateTaylorCoeff (outerChargeCoeff T K upper R q Q y) H j l =
      ∑ m ∈ (dummyLeftIndices S K).filter (fun m => (∑ i, S.left.weight i * m i) = j),
        (iteratedDeriv l (fun v => T.leftTail true m upper ‖q‖ (16 * R)
          (passagePointB S q Q W y v) (outerRightProfilesB S Q W y.2.2.2.1)) H /
          (l.factorial : ℂ)) *
          fastMonomial (outerLeftProfilesB S q W y.2.2.1 1) m := by
  intro W
  unfold stateTaylorCoeff
  have hdom_H : passagePointB S q Q W y H ∈ additiveBParameterDomain T.geometry S
      T.profileRadius T.parameterRadius T.stateRadius upper ‖q‖ (16 * R) :=
    hdom_nhd.self_of_nhds
  have hev : (fun v => outerChargeCoeff T K upper R q Q y j v) =ᶠ[nhds H]
      fun v => ∑ m ∈ (dummyLeftIndices S K).filter (fun m => (∑ i, S.left.weight i * m i) = j),
        T.leftTail true m upper ‖q‖ (16 * R) (passagePointB S q Q W y v)
          (outerRightProfilesB S Q W y.2.2.2.1) *
          fastMonomial (outerLeftProfilesB S q W y.2.2.1 1) m :=
    hdom_nhd.mono fun v hv => outerChargeCoeff_eq T K upper hq_th h4qR hv hE_ball hH hj
  rw [hev.iteratedDeriv l |>.self_of_nhds]
  have hcd : ∀ m : Fin S.left.count → ℕ,
      ContDiffAt ℂ l (fun v =>
        T.leftTail true m upper ‖q‖ (16 * R) (passagePointB S q Q W y v)
          (outerRightProfilesB S Q W y.2.2.2.1) *
          fastMonomial (outerLeftProfilesB S q W y.2.2.1 1) m) H := by
    intro m
    have hpt : AnalyticAt ℂ (fun v : ℂ => passagePointB S q Q W y v) H := by
      unfold passagePointB; exact analyticAt_const.prod analyticAt_id
    have hmap : AnalyticAt ℂ
        (fun v : ℂ => (passagePointB S q Q W y v, outerRightProfilesB S Q W y.2.2.2.1)) H :=
      hpt.prod analyticAt_const
    have han : AnalyticAt ℂ (fun v : ℂ => T.leftTail true m upper ‖q‖ (16 * R)
        (passagePointB S q Q W y v) (outerRightProfilesB S Q W y.2.2.2.1)) H :=
      AnalyticAt.comp
        (f := fun v : ℂ => (passagePointB S q Q W y v, outerRightProfilesB S Q W y.2.2.2.1))
        (T.left_tail_analytic true m upper ‖q‖ (16 * R) hq_th h4qR
          (passagePointB S q Q W y H, outerRightProfilesB S Q W y.2.2.2.1) ⟨hdom_H, hH⟩) hmap
    exact han.contDiffAt.mul contDiffAt_const
  rw [iteratedDeriv_finset_sum _ _ l H (fun m _ => hcd m), Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [iteratedDeriv_mul_const_field]
  ring

end Hilbert16.AdditiveB
