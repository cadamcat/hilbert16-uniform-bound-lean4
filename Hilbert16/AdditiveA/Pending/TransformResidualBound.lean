import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.FormalGraphGevrey
import Hilbert16.AdditiveA.FormalSlopeGevrey
import Hilbert16.AdditiveA.FormalTransform
import Hilbert16.AdditiveA.FormalTransformGevrey
import Hilbert16.AdditiveA.FormalTransformResidual
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.Pending.DerivCauchy
import Hilbert16.AdditiveA.Pending.EulerCauchy
import Hilbert16.AdditiveA.Pending.ForcingCenter
import Hilbert16.AdditiveA.Pending.FormalGraphAnalytic
import Hilbert16.AdditiveA.Pending.FormalTransformAnalytic
import Hilbert16.AdditiveA.Pending.FormalTransformZero
import Hilbert16.AdditiveA.Pending.SumGeomDeriv
import Hilbert16.AdditiveA.Pending.TransformResidualOrder
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-! # The residual of the formal fiber change at small `h` -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric
open Complex
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Real

private lemma sum_half_pow_le_two (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have hsum : ∀ n : ℕ,
      ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hsum]
  have : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

private lemma sum_geom_le_two {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (n : ℕ) :
    ∑ j ∈ Finset.range n, q ^ j ≤ 2 := by
  have hp : ∀ j : ℕ, q ^ j ≤ (1 / 2 : ℝ) ^ j := by
    intro j
    exact pow_le_pow_left₀ hq0 hq j
  calc
    ∑ j ∈ Finset.range n, q ^ j ≤ ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j :=
      Finset.sum_le_sum fun j _ => hp j
    _ ≤ 2 := sum_half_pow_le_two n

private lemma sum_nat_mul_geom_le_four {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2)
    (n : ℕ) :
    ∑ j ∈ Finset.range n, (j : ℝ) * q ^ j ≤ 4 := by
  have hp : ∀ j : ℕ, (j : ℝ) * q ^ j ≤ ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j := by
    intro j
    have hpow : q ^ j ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_left₀ hq0 hq j
    have hmul := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    calc
      (j : ℝ) * q ^ j ≤ (j : ℝ) * (1 / 2 : ℝ) ^ j := hmul
      _ ≤ ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j := by
        exact mul_le_mul_of_nonneg_right (by linarith)
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j)
  calc
    ∑ j ∈ Finset.range n, (j : ℝ) * q ^ j ≤
        ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j :=
      Finset.sum_le_sum fun j _ => hp j
    _ ≤ 4 := sum_succ_mul_half_pow_le n

private lemma sum_geom_tail_le_two_mul {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2)
    (J : ℕ) (hJ : 1 ≤ J) :
    ∑ j ∈ Finset.Ico 1 J, q ^ j ≤ 2 * q := by
  have htail :
      ∑ j ∈ Finset.Ico 1 J, q ^ j = q * ∑ i ∈ Finset.range (J - 1), q ^ i := by
    calc
      ∑ j ∈ Finset.Ico 1 J, q ^ j = ∑ i ∈ Finset.range (J - 1), q ^ (i + 1) := by
        symm
        refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_range] at hi
          simp only [Finset.mem_Ico]
          omega
        · intro i hi i' hi' heq
          exact Nat.add_right_cancel heq
        · intro j hj
          rw [Finset.mem_Ico] at hj
          refine ⟨j - 1, ?_, by omega⟩
          rw [Finset.mem_range]
          omega
        · intro i hi
          rfl
      _ = q * ∑ i ∈ Finset.range (J - 1), q ^ i := by
        simp_rw [pow_succ]
        rw [← Finset.sum_mul]
        ring
  calc
    ∑ j ∈ Finset.Ico 1 J, q ^ j = q * ∑ i ∈ Finset.range (J - 1), q ^ i := htail
    _ ≤ q * 2 := mul_le_mul_of_nonneg_left (sum_geom_le_two hq0 hq (J - 1)) hq0
    _ = 2 * q := by ring

private lemma sum_shifted_geom_le_two_mul {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2)
    (n : ℕ) :
    ∑ i ∈ Finset.range n, q ^ (i + 1) ≤ 2 * q := by
  calc
    ∑ i ∈ Finset.range n, q ^ (i + 1) = q * ∑ i ∈ Finset.range n, q ^ i := by
      simp_rw [pow_succ]
      rw [← Finset.sum_mul]
      ring
    _ ≤ q * 2 := mul_le_mul_of_nonneg_left (sum_geom_le_two hq0 hq n) hq0
    _ = 2 * q := by ring

private lemma factorial_le_pow_of_lt {j J : ℕ} (hj : j < J) :
    (j.factorial : ℝ) ≤ (J : ℝ) ^ j := by
  have hfac : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by
    exact_mod_cast Nat.factorial_le_pow j
  exact hfac.trans (by
    gcongr)

private lemma gevrey_factorial_geom {K c : ℝ} {j J : ℕ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hJ : 1 ≤ J) (hj : j < J) :
    K ^ (j + 1) * (j.factorial : ℝ) * (c / J) ^ j ≤ K * (K * c) ^ j := by
  have hJpos : (0 : ℝ) < J := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hJ
  have hJne : (J : ℝ) ≠ 0 := ne_of_gt hJpos
  have hfac := factorial_le_pow_of_lt hj
  calc
    K ^ (j + 1) * (j.factorial : ℝ) * (c / J) ^ j ≤
        K ^ (j + 1) * (J : ℝ) ^ j * (c / J) ^ j := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_left hfac (pow_nonneg hK (j + 1))
          · exact pow_nonneg (div_nonneg hc hJpos.le) j
    _ = K * (K * c) ^ j := by
      rw [div_pow]
      field_simp [hJne]
      rw [pow_succ]
      ring

private theorem norm_iteratedDeriv_le_of_sphere_bound {c : ℂ} {R C : ℝ} {f : ℂ → ℂ}
    (n : ℕ) (hR : 0 < R) (hf : DiffContOnCl ℂ f (ball c R))
    (hC : ∀ z ∈ sphere c R, ‖f z‖ ≤ C) :
    ‖iteratedDeriv n f c‖ ≤ n.factorial * C / R ^ n := by
  have hp (z) (hz : z ∈ sphere c R) :
      ‖(z - c)⁻¹ ^ (n + 1) • f z‖ ≤ C / (R ^ n * R) := by
    simpa [norm_smul, norm_pow, norm_inv, ← div_eq_inv_mul, mem_sphere_iff_norm.1 hz] using!
      (div_le_div_iff_of_pos_right (mul_pos (pow_pos hR n) hR)).2 (hC z hz)
  have hform : ∮ z in C(c, R), (z - c)⁻¹ ^ (n + 1) • f z =
      (2 * π * I / n.factorial) • iteratedDeriv n f c := by
    simpa [one_div, inv_pow] using
      (DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul hR n hf)
  have hq : iteratedDeriv n f c = n.factorial • (2 * π * I)⁻¹ •
      ∮ z in C(c, R), (z - c)⁻¹ ^ (n + 1) • f z := by
    have hne : (2 * π * I / n.factorial) ≠ 0 := by simp [Nat.factorial_ne_zero]
    rw [← inv_smul_smul₀ hne (iteratedDeriv n f c), inv_div, div_eq_inv_mul, mul_comm,
      ← nsmul_eq_mul, smul_assoc]
    rw [← hform]
  calc
    ‖iteratedDeriv n f c‖ = ‖n.factorial • (2 * π * I)⁻¹ •
        ∮ z in C(c, R), (z - c)⁻¹ ^ (n + 1) • f z‖ := by rw [hq]
    _ ≤ n.factorial * (R * (C / (R ^ (n + 1)))) := by
      rw [RCLike.norm_nsmul (K := ℂ), nsmul_eq_mul,
        mul_le_mul_iff_right₀ (by positivity)]
      exact circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hp
    _ = n.factorial * C / R ^ n := by grind

set_option maxHeartbeats 4000000 in
private theorem norm_le_of_iteratedDeriv_zero_local {f : ℂ → ℂ} {ρ ρ' M : ℝ} {J : ℕ}
    (hρ : 0 < ρ) (hρρ' : ρ < ρ')
    (hf : DifferentiableOn ℂ f (ball 0 ρ'))
    (hM : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖f z‖ ≤ M)
    (hJ : ∀ k < J, iteratedDeriv k f 0 = 0)
    {z : ℂ} (hz : ‖z‖ ≤ ρ / 2) :
    ‖f z‖ ≤ 2 * M * (‖z‖ / ρ) ^ J := by
  have h0 : (0 : ℂ) ∈ closedBall 0 ρ := by
    rw [mem_closedBall_zero_iff]
    simpa using hρ.le
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (f 0)) (hM 0 h0)
  have hρ' : 0 < ρ' := lt_trans hρ hρρ'
  have hclosed : closedBall (0 : ℂ) ρ ⊆ ball 0 ρ' :=
    Metric.closedBall_subset_ball hρρ'
  have hdc : DiffContOnCl ℂ f (ball 0 ρ) := hf.diffContOnCl_ball hclosed
  have hC : ∀ w ∈ sphere (0 : ℂ) ρ, ‖f w‖ ≤ M := fun w hw =>
    hM w (Metric.sphere_subset_closedBall hw)
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ
      (fun n => iteratedDeriv n f 0 / (n.factorial : ℂ))
  have ha : AnalyticAt ℂ f 0 :=
    hf.analyticOnNhd isOpen_ball 0 (by simpa [mem_ball_zero_iff] using hρ')
  have hp : HasFPowerSeriesAt f p 0 := by simpa [p] using ha.hasFPowerSeriesAt
  have hcoeff : ∀ n : ℕ, ‖p n‖ ≤ M / ρ ^ n := by
    intro n
    have hn := norm_iteratedDeriv_le_of_sphere_bound n hρ hdc hC
    have hpn : ‖p n‖ = ‖iteratedDeriv n f 0‖ / (n.factorial : ℝ) := by
      simp [p]
    rw [hpn]
    have hfact : 0 < (n.factorial : ℝ) := by positivity
    calc
      ‖iteratedDeriv n f 0‖ / (n.factorial : ℝ) ≤
          (n.factorial * M / ρ ^ n) / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_right hn (by positivity)
      _ = M / ρ ^ n := by field_simp [ne_of_gt hfact]
  let rbar : NNReal := ⟨ρ, hρ.le⟩
  have hrbar : 0 < rbar := by exact_mod_cast hρ
  have hdfclosed : DifferentiableOn ℂ f (closedBall (0 : ℂ) ρ) := hf.mono hclosed
  have hballseries := hdfclosed.hasFPowerSeriesOnBall hrbar
  obtain ⟨_, hlocal⟩ := hp
  have hglobal : HasFPowerSeriesOnBall f p 0 rbar := hlocal.exchange_radius hballseries
  have hzlt : ‖z‖ < (rbar : ℝ) := by
    change ‖z‖ < ρ
    linarith [hz, hρ]
  have hzseries : z ∈ Metric.eball (0 : ℂ) rbar := by
    exact mem_eball_zero_iff.mpr (ENNReal.coe_lt_coe.mpr (by exact_mod_cast hzlt))
  have hsum : HasSum (fun n : ℕ => p n (fun _ : Fin n => z)) (f z) := by
    simpa using hglobal.hasSum hzseries
  have hpartial : p.partialSum J = 0 := by
    funext w
    simp only [FormalMultilinearSeries.partialSum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    simp [p, hJ i hi]
  have hsumzero : ∑ n ∈ Finset.range J, p n (fun _ : Fin n => z) = 0 := by
    have := congrFun hpartial z
    simpa [FormalMultilinearSeries.partialSum] using this
  let q : ℝ := ‖z‖ / ρ
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq : q ≤ 1 / 2 := by
    dsimp [q]
    exact (div_le_iff₀ hρ).2 (by nlinarith)
  have hterm : ∀ n : ℕ, ‖p n (fun _ : Fin n => z)‖ ≤ M * q ^ n := by
    intro n
    calc
      ‖p n (fun _ : Fin n => z)‖ ≤ ‖p n‖ * ‖z‖ ^ n := by
        simpa using (p n).le_opNorm (fun _ : Fin n => z)
      _ ≤ (M / ρ ^ n) * ‖z‖ ^ n :=
        mul_le_mul_of_nonneg_right (hcoeff n) (pow_nonneg (norm_nonneg z) n)
      _ = M * q ^ n := by
        rw [div_pow]
        field_simp [ne_of_gt hρ]
  have htail := norm_sub_le_of_geometric_bound_of_hasSum (by linarith) hterm hsum J
  have htail' : ‖f z‖ ≤ M * q ^ J / (1 - q) := by
    rw [hsumzero] at htail
    simpa using htail
  have hden : 1 / 2 ≤ 1 - q := by linarith
  calc
    ‖f z‖ ≤ M * q ^ J / (1 - q) := htail'
    _ ≤ M * q ^ J / (1 / 2) := by gcongr
    _ = 2 * M * (‖z‖ / ρ) ^ J := by dsimp [q]; ring

private theorem formalTransform_differentiableOn_fiber (S : AdditiveASpec)
    {ρ₀ η₀ r₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρS : ρ₀ ≤ S.profileRadius)
    (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀) (hηS : η₀ ≤ S.parameterRadius)
    (hr₀ : 0 < r₀) (hr₀S : r₀ ≤ S.stateRadius / 8)
    (j : ℕ) {X : FormalPoint S} (hX : X ∈ formalRoom S (ρ₀ / 4) η₀) :
    DifferentiableOn ℂ (formalTransform S j X) (ball 0 (r₀ / 2)) := by
  obtain ⟨han, _⟩ := formal_transform_analytic S hρ₀ hρS hρ1 hη₀ hηS j
  intro v hv
  have hvnorm : ‖v‖ < r₀ / 2 := by
    simpa [mem_ball_zero_iff] using hv
  have hvsmall : ‖v‖ < S.stateRadius / 4 := by
    have hrad : r₀ / 2 < S.stateRadius / 4 := by
      nlinarith [S.stateRadius_positive]
    exact lt_trans hvnorm hrad
  have hX' : X ∈ formalRoom S ρ₀ η₀ :=
    formalRoom_mono S (by linarith) hX
  have hpair := han (X, v) ⟨hX', by simpa [mem_ball_zero_iff] using hvsmall⟩
  have hmap : AnalyticAt ℂ (fun z : ℂ => (X, z)) v := analyticAt_const.prod analyticAt_id
  exact (hpair.comp_of_eq hmap rfl).differentiableAt.differentiableWithinAt

private theorem formalTransform_fiber_deriv_bound (S : AdditiveASpec)
    {ρ₀ η₀ r₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρS : ρ₀ ≤ S.profileRadius)
    (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀) (hηS : η₀ ≤ S.parameterRadius)
    (hr₀ : 0 < r₀) (hr₀S : r₀ ≤ S.stateRadius / 8) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ j : ℕ, ∀ X ∈ formalRoom S (ρ₀ / 4) η₀, ∀ v : ℂ, ‖v‖ < r₀ / 2 →
      ‖formalTransform S j X v‖ ≤ K ^ (j + 1) * (j.factorial : ℝ))
    (j : ℕ) {X : FormalPoint S} (hX : X ∈ formalRoom S (ρ₀ / 8) η₀)
    {u : ℂ} (hu : ‖u‖ ≤ r₀ / 4) :
    ‖deriv (formalTransform S j X) u‖ ≤
      4 / r₀ * (K ^ (j + 1) * (j.factorial : ℝ)) := by
  have hX' : X ∈ formalRoom S (ρ₀ / 4) η₀ := formalRoom_mono S (by linarith) hX
  have hdiff := formalTransform_differentiableOn_fiber S hρ₀ hρS hρ1 hη₀ hηS hr₀ hr₀S j hX'
  have huBall : u ∈ ball (0 : ℂ) (r₀ / 2) := by
    rw [mem_ball_zero_iff]
    linarith
  have hM : ∀ v ∈ ball (0 : ℂ) (r₀ / 2),
      ‖formalTransform S j X v‖ ≤ K ^ (j + 1) * (j.factorial : ℝ) := by
    intro v hv
    have hv' : ‖v‖ < r₀ / 2 := by simpa [mem_ball_zero_iff] using hv
    exact hbound j X hX' v hv'
  have hCauchy := norm_deriv_le_of_ball hdiff hM huBall
  have hCauchy' : ‖deriv (formalTransform S j X) u‖ ≤
      K ^ (j + 1) * (j.factorial : ℝ) / (r₀ / 2 - ‖u‖) := by
    simpa only [sub_zero] using hCauchy
  have hden : r₀ / 4 ≤ r₀ / 2 - ‖u‖ := by linarith
  have hnonneg : 0 ≤ K ^ (j + 1) * (j.factorial : ℝ) := by positivity
  calc
    ‖deriv (formalTransform S j X) u‖ ≤
        K ^ (j + 1) * (j.factorial : ℝ) / (r₀ / 2 - ‖u‖) := hCauchy'
    _ ≤ K ^ (j + 1) * (j.factorial : ℝ) / (r₀ / 4) := by
      gcongr
    _ = 4 / r₀ * (K ^ (j + 1) * (j.factorial : ℝ)) := by
      field_simp [ne_of_gt hr₀]

private theorem formalTransform_sub_const_quadratic (S : AdditiveASpec)
    {ρ₀ η₀ r₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρS : ρ₀ ≤ S.profileRadius)
    (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀) (hηS : η₀ ≤ S.parameterRadius)
    (hr₀ : 0 < r₀) (hr₀S : r₀ ≤ S.stateRadius / 8) {K : ℝ}
    (hcoeff : ∀ j : ℕ, ∀ X ∈ formalRoom S (ρ₀ / 4) η₀, ∀ v : ℂ, ‖v‖ < r₀ / 2 →
      ‖formalTransform S j X v‖ ≤ K ^ (j + 1) * (j.factorial : ℝ))
    (j : ℕ) (hj : 0 < j) {X : FormalPoint S}
    (hX : X ∈ formalRoom S (ρ₀ / 4) η₀) {u : ℂ} (hu : ‖u‖ ≤ r₀ / 4) :
    ‖formalTransform S j X u - formalTransform S j X 0‖ ≤
      16 / r₀ ^ 2 * (K ^ (j + 1) * (j.factorial : ℝ)) * ‖u‖ ^ 2 := by
  let f : ℂ → ℂ := fun v => formalTransform S j X v - formalTransform S j X 0
  have hX' : X ∈ formalRoom S ρ₀ η₀ := formalRoom_mono S (by linarith) hX
  have han0 := formal_transform_at_zero S hρ₀ hρS hρ1 hη₀ hηS j X hX'
  have hderiv0 : deriv (formalTransform S j X) 0 = 0 := by
    simpa [Nat.ne_of_gt hj] using han0.2
  have hvanish : ∀ k < 2, iteratedDeriv k f 0 = 0 := by
    intro k hk
    interval_cases k
    · simp [f]
    · simp only [iteratedDeriv_one]
      simp [f, hderiv0]
  obtain ⟨han, _⟩ := formal_transform_analytic S hρ₀ hρS hρ1 hη₀ hηS j
  have hXroom : X ∈ formalRoom S ρ₀ η₀ := formalRoom_mono S (by linarith) hX
  have hTanalytic : AnalyticOnNhd ℂ (formalTransform S j X)
      (ball 0 (S.stateRadius / 4)) := by
    intro v hv
    have hpair := han (X, v) ⟨hXroom, hv⟩
    have hmap : AnalyticAt ℂ (fun w : ℂ => (X, w)) v := analyticAt_const.prod analyticAt_id
    exact hpair.comp_of_eq hmap rfl
  have hdifff : DifferentiableOn ℂ f (ball 0 (S.stateRadius / 4)) := by
    exact hTanalytic.differentiableOn.sub ((differentiableOn_const _).mono (Set.subset_univ _))
  have hr₀big : r₀ / 2 < S.stateRadius / 4 := by nlinarith [S.stateRadius_positive]
  have hclosedSub : closedBall (0 : ℂ) (r₀ / 2) ⊆ ball 0 (S.stateRadius / 4) :=
    Metric.closedBall_subset_ball hr₀big
  have hTdiffClosed : DifferentiableOn ℂ (formalTransform S j X)
      (closedBall (0 : ℂ) (r₀ / 2)) := hTanalytic.differentiableOn.mono hclosedSub
  have hTcont : ContinuousOn (formalTransform S j X) (closedBall (0 : ℂ) (r₀ / 2)) :=
    hTdiffClosed.continuousOn
  have hopenBound : MapsTo (formalTransform S j X) (ball 0 (r₀ / 2))
      (closedBall 0 (K ^ (j + 1) * (j.factorial : ℝ))) := by
    intro v hv
    rw [mem_closedBall_zero_iff]
    exact hcoeff j X (formalRoom_mono S (by linarith) hX) v
      (by simpa [mem_ball_zero_iff] using hv)
  have hclosedRange : closure
      (formalTransform S j X '' ball (0 : ℂ) (r₀ / 2)) ⊆
      closedBall 0 (K ^ (j + 1) * (j.factorial : ℝ)) :=
    closure_minimal (Set.image_subset_iff.mpr hopenBound) isClosed_closedBall
  have hclosureBall : closure (ball (0 : ℂ) (r₀ / 2)) = closedBall 0 (r₀ / 2) :=
    closure_ball 0 (by positivity)
  have hTcont' : ContinuousOn (formalTransform S j X) (closure (ball (0 : ℂ) (r₀ / 2))) := by
    rw [hclosureBall]
    exact hTcont
  have himage : formalTransform S j X '' closedBall (0 : ℂ) (r₀ / 2) =
      closure (formalTransform S j X '' ball (0 : ℂ) (r₀ / 2)) := by
    rw [← hclosureBall]
    have hcompact : IsCompact (closure (ball (0 : ℂ) (r₀ / 2))) := by
      rw [hclosureBall]
      exact isCompact_closedBall (0 : ℂ) (r₀ / 2)
    exact image_closure_of_isCompact hcompact hTcont'
  have hM : ∀ v ∈ closedBall (0 : ℂ) (r₀ / 2),
      ‖f v‖ ≤ 2 * (K ^ (j + 1) * (j.factorial : ℝ)) := by
    intro v hv
    have hvnorm : ‖v‖ ≤ r₀ / 2 := by
      simpa [mem_closedBall_zero_iff] using hv
    have hboundv : ‖formalTransform S j X v‖ ≤ K ^ (j + 1) * (j.factorial : ℝ) := by
      have hv' : v ∈ closedBall (0 : ℂ) (r₀ / 2) := by
        rw [mem_closedBall_zero_iff]
        exact hvnorm.trans (by linarith)
      have himagev : formalTransform S j X v ∈
          formalTransform S j X '' closedBall (0 : ℂ) (r₀ / 2) := ⟨v, hv', rfl⟩
      rw [himage] at himagev
      simpa [mem_closedBall_zero_iff] using hclosedRange himagev
    have hbound0 := hcoeff j X (formalRoom_mono S (by linarith) hX) 0 (by simp; linarith)
    calc
      ‖f v‖ ≤ ‖formalTransform S j X v‖ + ‖formalTransform S j X 0‖ := norm_sub_le _ _
      _ ≤ 2 * (K ^ (j + 1) * (j.factorial : ℝ)) := by linarith
  have hu' : ‖u‖ ≤ (r₀ / 2) / 2 := by
    calc
      ‖u‖ ≤ r₀ / 4 := hu
      _ = (r₀ / 2) / 2 := by ring
  have hschwarz := norm_le_of_iteratedDeriv_zero_local (f := f) (ρ := r₀ / 2)
    (ρ' := S.stateRadius / 4) (M := 2 * (K ^ (j + 1) * (j.factorial : ℝ)))
    (by positivity) hr₀big hdifff hM hvanish hu'
  have hfinal : ‖f u‖ ≤ 16 / r₀ ^ 2 * (K ^ (j + 1) * (j.factorial : ℝ)) * ‖u‖ ^ 2 := calc
    ‖f u‖ ≤ 2 * (2 * (K ^ (j + 1) * (j.factorial : ℝ))) * (‖u‖ / (r₀ / 2)) ^ 2 := hschwarz
    _ = 16 / r₀ ^ 2 * (K ^ (j + 1) * (j.factorial : ℝ)) * ‖u‖ ^ 2 := by
      field_simp [ne_of_gt hr₀]
      ring
  simpa [f] using hfinal

private theorem formalTransformPartial_sub_eq_tail (S : AdditiveASpec) (J : ℕ)
    (hJ : 1 ≤ J) (X : FormalPoint S) (u h : ℂ) :
    formalTransformPartial S J X u h - formalTransformPartial S J X 0 h - u =
      ∑ i ∈ Finset.range (J - 1),
        (formalTransform S (i + 1) X u - formalTransform S (i + 1) X 0) * h ^ (i + 1) := by
  have hJ' : (J - 1) + 1 = J := Nat.sub_add_cancel hJ
  have hsumU :
      (∑ j ∈ Finset.range J, formalTransform S j X u * h ^ j) =
        u + ∑ i ∈ Finset.range (J - 1), formalTransform S (i + 1) X u * h ^ (i + 1) := by
    rw [← hJ', Finset.sum_range_succ']
    simpa [formalTransform_zero, add_comm]
  have hsum0 :
      (∑ j ∈ Finset.range J, formalTransform S j X 0 * h ^ j) =
        0 + ∑ i ∈ Finset.range (J - 1), formalTransform S (i + 1) X 0 * h ^ (i + 1) := by
    rw [← hJ', Finset.sum_range_succ']
    simp [formalTransform_zero]
  unfold formalTransformPartial
  rw [hsumU, hsum0]
  have hcancel :
      (u + ∑ i ∈ Finset.range (J - 1), formalTransform S (i + 1) X u * h ^ (i + 1)) -
        (0 + ∑ i ∈ Finset.range (J - 1), formalTransform S (i + 1) X 0 * h ^ (i + 1)) - u =
      (∑ i ∈ Finset.range (J - 1), formalTransform S (i + 1) X u * h ^ (i + 1)) -
        (∑ i ∈ Finset.range (J - 1), formalTransform S (i + 1) X 0 * h ^ (i + 1)) := by
    abel
  rw [hcancel, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem formalTransformPartial_eq_head_tail (S : AdditiveASpec) (J : ℕ)
    (hJ : 1 ≤ J) (X : FormalPoint S) (u h : ℂ) :
    formalTransformPartial S J X u h = u +
      ∑ i ∈ Finset.range (J - 1), formalTransform S (i + 1) X u * h ^ (i + 1) := by
  have hJ' : (J - 1) + 1 = J := Nat.sub_add_cancel hJ
  unfold formalTransformPartial
  rw [← hJ', Finset.sum_range_succ']
  simpa [formalTransform_zero, add_comm]

private theorem deriv_formalTransformPartial (S : AdditiveASpec) (J : ℕ)
    (X : FormalPoint S) (u h : ℂ)
    (hdiff : ∀ j ∈ Finset.range J,
      DifferentiableAt ℂ (formalTransform S j X) u) :
    deriv (fun u' => formalTransformPartial S J X u' h) u =
      ∑ j ∈ Finset.range J, deriv (formalTransform S j X) u * h ^ j := by
  change deriv (fun u' => ∑ j ∈ Finset.range J,
    formalTransform S j X u' * h ^ j) u = _
  rw [deriv_fun_sum]
  · simp_rw [deriv_mul_const_field]
  · intro j hj
    exact (hdiff j hj).mul_const _

private theorem formalField_bound_on_formalRoom (S : AdditiveASpec) {ρ η : ℝ}
    (hρS : ρ ≤ S.profileRadius) (hηS : η ≤ S.parameterRadius)
    {X : FormalPoint S} (hX : X ∈ formalRoom S ρ η) {v : ℂ}
    (hv : ‖v‖ < S.stateRadius) : ‖formalField S X v‖ ≤ S.field.bound := by
  let slowCoords : ComplexSpace S.slow.count := fun i =>
    X (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))
  let slowAndClock : ComplexSpace (S.slow.count + 1) := fun i =>
    X (Fin.castAdd S.ordinaryDimension i)
  let etaCoords : ComplexSpace S.ordinaryDimension := fun i =>
    X (Fin.natAdd (S.slow.count + 1) i)
  have hslowCoords : ‖slowCoords‖ ≤ ‖slowAndClock‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    exact norm_le_pi_norm slowAndClock (Fin.castAdd 1 i)
  have hslow : ‖slowCoords‖ < S.profileRadius := by
    exact hslowCoords.trans_lt (lt_of_lt_of_le hX.1 hρS)
  have heta : ‖etaCoords - complexify S.parameterCenter‖ < S.parameterRadius :=
    lt_of_lt_of_le (by simpa [etaCoords] using hX.2) hηS
  have hdom := S.larger_room slowCoords v etaCoords hslow hv heta
  have hargs : formalFieldArgs S X v =
      Fin.append (Fin.append slowCoords (fun _ : Fin 1 => v)) etaCoords := rfl
  rw [formalField, hargs]
  exact S.field.bounded _ hdom

private theorem formalFieldArgs_analyticAt_state (S : AdditiveASpec) (X : FormalPoint S)
    (v : ℂ) : AnalyticAt ℂ (fun w : ℂ => formalFieldArgs S X w) v := by
  apply analyticAt_pi_iff.mpr
  intro i
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i =>
      have hcoord : AnalyticAt ℂ
          (fun _ : ℂ => X (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))) v := analyticAt_const
      simpa [formalFieldArgs] using hcoord
    | right i =>
      have hstate : AnalyticAt ℂ (fun w : ℂ => w) v := analyticAt_id
      simpa [formalFieldArgs] using hstate
  | right i =>
    have hcoord : AnalyticAt ℂ (fun _ : ℂ => X (Fin.natAdd (S.slow.count + 1) i)) v :=
      analyticAt_const
    simpa [formalFieldArgs] using hcoord

private theorem formalField_analyticOn_state (S : AdditiveASpec) {ρ η : ℝ}
    (hρS : ρ ≤ S.profileRadius) (hηS : η ≤ S.parameterRadius)
    {X : FormalPoint S} (hX : X ∈ formalRoom S ρ η) :
    AnalyticOnNhd ℂ (formalField S X) (ball 0 S.stateRadius) := by
  intro v hv
  have hv' : ‖v‖ < S.stateRadius := by simpa [mem_ball_zero_iff] using hv
  have hfield := S.field.analytic (formalFieldArgs S X v)
    (by
      let slowCoords : ComplexSpace S.slow.count := fun i =>
        X (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))
      let slowAndClock : ComplexSpace (S.slow.count + 1) := fun i =>
        X (Fin.castAdd S.ordinaryDimension i)
      let etaCoords : ComplexSpace S.ordinaryDimension := fun i =>
        X (Fin.natAdd (S.slow.count + 1) i)
      have hslowCoords : ‖slowCoords‖ ≤ ‖slowAndClock‖ := by
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
        intro i
        exact norm_le_pi_norm slowAndClock (Fin.castAdd 1 i)
      have hslow : ‖slowCoords‖ < S.profileRadius :=
        hslowCoords.trans_lt (lt_of_lt_of_le hX.1 hρS)
      have heta : ‖etaCoords - complexify S.parameterCenter‖ < S.parameterRadius :=
        lt_of_lt_of_le (by simpa [etaCoords] using hX.2) hηS
      have hdom := S.larger_room slowCoords v etaCoords hslow hv' heta
      have hargs : formalFieldArgs S X v =
          Fin.append (Fin.append slowCoords (fun _ : Fin 1 => v)) etaCoords := rfl
      simpa [hargs] using hdom)
  exact hfield.comp (formalFieldArgs_analyticAt_state S X v)

private theorem formalField_state_lipschitz (S : AdditiveASpec) {ρ η : ℝ}
    (hρS : ρ ≤ S.profileRadius) (hηS : η ≤ S.parameterRadius)
    {X : FormalPoint S} (hX : X ∈ formalRoom S ρ η)
    {v w : ℂ} (hv : ‖v‖ ≤ S.stateRadius / 2) (hw : ‖w‖ ≤ S.stateRadius / 2) :
    ‖formalField S X v - formalField S X w‖ ≤
      2 * S.field.bound / S.stateRadius * ‖v - w‖ := by
  let g : ℂ → ℂ := formalField S X
  have hdiffOn : DifferentiableOn ℂ g (ball 0 S.stateRadius) :=
    (formalField_analyticOn_state S hρS hηS hX).differentiableOn
  have hbound : ∀ z ∈ ball (0 : ℂ) S.stateRadius, ‖g z‖ ≤ S.field.bound := by
    intro z hz
    have hz' : ‖z‖ < S.stateRadius := by simpa [mem_ball_zero_iff] using hz
    exact formalField_bound_on_formalRoom S hρS hηS hX hz'
  have hderiv : ∀ z ∈ closedBall (0 : ℂ) (S.stateRadius / 2),
      ‖deriv g z‖ ≤ 2 * S.field.bound / S.stateRadius := by
    intro z hz
    have hz' : ‖z‖ ≤ S.stateRadius / 2 := by
      simpa [mem_closedBall_zero_iff] using hz
    have hzball : z ∈ ball (0 : ℂ) S.stateRadius := by
      rw [mem_ball_zero_iff]
      linarith [S.stateRadius_positive]
    have hC := norm_deriv_le_of_ball hdiffOn hbound hzball
    have hden : S.stateRadius / 2 ≤ S.stateRadius - ‖z‖ := by linarith
    have hhalf : 0 < S.stateRadius / 2 := div_pos S.stateRadius_positive (by norm_num)
    calc
      ‖deriv g z‖ ≤ S.field.bound / (S.stateRadius - ‖z‖) := by
        simpa only [sub_zero] using hC
      _ ≤ S.field.bound / (S.stateRadius / 2) :=
        div_le_div_of_nonneg_left S.field.bound_positive.le hhalf hden
      _ = 2 * S.field.bound / S.stateRadius := by field_simp [ne_of_gt S.stateRadius_positive]
  have hconvex : Convex ℝ (closedBall (0 : ℂ) (S.stateRadius / 2)) :=
    convex_closedBall _ _
  have hv' : v ∈ closedBall (0 : ℂ) (S.stateRadius / 2) := by
    rw [mem_closedBall_zero_iff]
    exact hv
  have hw' : w ∈ closedBall (0 : ℂ) (S.stateRadius / 2) := by
    rw [mem_closedBall_zero_iff]
    exact hw
  have hLip := Convex.norm_image_sub_le_of_norm_deriv_le (f := g)
    (s := closedBall (0 : ℂ) (S.stateRadius / 2)) (x := v) (y := w)
    (fun z hz => by
      have hz' : ‖z‖ ≤ S.stateRadius / 2 := by
        simpa [mem_closedBall_zero_iff] using hz
      have hzball : z ∈ ball (0 : ℂ) S.stateRadius := by
        rw [mem_ball_zero_iff]
        linarith [S.stateRadius_positive]
      exact hdiffOn.differentiableAt (isOpen_ball.mem_nhds hzball))
    hderiv hconvex hv' hw'
  simpa [norm_sub_rev] using hLip

private lemma formalRoom_isOpen_residual (S : AdditiveASpec) (ρ η : ℝ) :
    IsOpen (formalRoom S ρ η) := by
  have hslow : Continuous (fun X : FormalPoint S =>
      ‖fun i : Fin (S.slow.count + 1) => X (Fin.castAdd S.ordinaryDimension i)‖) := by fun_prop
  have hparameter : Continuous (fun X : FormalPoint S =>
      ‖(fun i : Fin S.ordinaryDimension =>
        X (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖) := by fun_prop
  rw [formalRoom]
  exact (hslow.isOpen_preimage (Iio ρ) isOpen_Iio).inter
    (hparameter.isOpen_preimage (Iio η) isOpen_Iio)

private theorem formalEuler_joint_analytic (S : AdditiveASpec) {U : Set (FormalPoint S)}
    {V : Set ℂ} (F : FormalPoint S × ℂ → ℂ)
    (hUV : IsOpen (U ×ˢ V)) (hF : AnalyticOnNhd ℂ F (U ×ˢ V)) :
    AnalyticOnNhd ℂ (fun p => formalEuler S (fun Y => F (Y, p.2)) p.1) (U ×ˢ V) := by
  have hderiv : AnalyticOnNhd ℂ (fun p => fderiv ℂ F p) (U ×ˢ V) := hF.fderiv
  let eval : Fin (S.slow.count + 1) →
      (FormalPoint S × ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := fun i =>
    ContinuousLinearMap.apply ℂ ℂ
      (Pi.single (Fin.castAdd S.ordinaryDimension i) 1, (0 : ℂ))
  let term : Fin (S.slow.count + 1) → FormalPoint S × ℂ → ℂ := fun i p =>
    (additiveSlowWeight S.slow i : ℂ) * p.1 (Fin.castAdd S.ordinaryDimension i) *
      eval i (fderiv ℂ F p)
  intro p hp
  have hsum : AnalyticAt ℂ (∑ i : Fin (S.slow.count + 1), term i) p := by
    apply Finset.analyticAt_sum Finset.univ
    intro i hi
    have hcoordinate : AnalyticAt ℂ
        (fun z : FormalPoint S × ℂ => z.1 (Fin.castAdd S.ordinaryDimension i)) p :=
      ((ContinuousLinearMap.proj (R := ℂ)
        (Fin.castAdd S.ordinaryDimension i)).analyticAt p.1).comp analyticAt_fst
    have heval : AnalyticAt ℂ (fun z => eval i (fderiv ℂ F z)) p :=
      (eval i).comp_analyticOnNhd hderiv p hp
    exact (analyticAt_const.mul hcoordinate).mul heval
  have hfun : ∀ q ∈ U ×ˢ V,
      formalEuler S (fun Y => F (Y, q.2)) q.1 =
        ∑ i : Fin (S.slow.count + 1), term i q := by
    intro q hq
    have hjointDiff : DifferentiableAt ℂ F q := (hF q hq).differentiableAt
    have hmapDiff : DifferentiableAt ℂ (fun Y : FormalPoint S => (Y, q.2)) q.1 :=
      (hasFDerivAt_prodMk_left (𝕜 := ℂ) q.1 q.2).differentiableAt
    have hmapDeriv : fderiv ℂ (fun Y : FormalPoint S => (Y, q.2)) q.1 =
        ContinuousLinearMap.inl ℂ (FormalPoint S) ℂ :=
      (hasFDerivAt_prodMk_left (𝕜 := ℂ) q.1 q.2).fderiv
    have hsliceDeriv : fderiv ℂ (fun Y : FormalPoint S => F (Y, q.2)) q.1 =
        (fderiv ℂ F q).comp (ContinuousLinearMap.inl ℂ (FormalPoint S) ℂ) := by
      change fderiv ℂ (F ∘ (fun Y : FormalPoint S => (Y, q.2))) q.1 = _
      rw [fderiv_comp q.1 hjointDiff hmapDiff, hmapDeriv]
    unfold formalEuler
    simp [term, eval, hsliceDeriv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]
  have heq : (∑ i : Fin (S.slow.count + 1), term i) =ᶠ[nhds p]
      (fun z => formalEuler S (fun Y => F (Y, z.2)) z.1) := by
    filter_upwards [hUV.mem_nhds hp] with z hz
    simpa only [Finset.sum_apply] using (hfun z hz).symm
  exact hsum.congr heq

private theorem formalDiagonal_norm_le_two (S : AdditiveASpec) {ρ η : ℝ}
    (hρ : ρ ≤ 1 / 2) {X : FormalPoint S} (hX : X ∈ formalRoom S ρ η) :
    ‖formalDiagonal S X‖ ≤ 2 := by
  have hZcoord := norm_le_pi_norm
    (fun i : Fin (S.slow.count + 1) => X (Fin.castAdd S.ordinaryDimension i))
    (Fin.last S.slow.count)
  have hZ : ‖X (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ < 1 / 2 :=
    lt_of_le_of_lt hZcoord (lt_of_lt_of_le hX.1 hρ)
  have hsign : ‖(S.sign : ℂ)‖ = 1 := by
    rcases S.sign_choice with h | h <;> simp [h]
  rw [formalDiagonal, norm_mul, hsign, one_mul]
  calc
    ‖(1 : ℂ) + X (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ ≤
        ‖(1 : ℂ)‖ + ‖X (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ := norm_add_le _ _
    _ ≤ 1 + 1 / 2 := by simp; linarith
    _ ≤ 2 := by norm_num

private theorem formalTransformPartial_small_bounds (S : AdditiveASpec)
    {ρ₀ η₀ r₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρS : ρ₀ ≤ S.profileRadius)
    (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀) (hηS : η₀ ≤ S.parameterRadius)
    (hr₀ : 0 < r₀) (hr₀S : r₀ ≤ S.stateRadius / 8) {K c : ℝ}
    (hK : 0 < K) (hc : 0 < c)
    (hcoeff : ∀ j : ℕ, ∀ X ∈ formalRoom S (ρ₀ / 4) η₀, ∀ v : ℂ, ‖v‖ < r₀ / 2 →
      ‖formalTransform S j X v‖ ≤ K ^ (j + 1) * (j.factorial : ℝ))
    (hgeom : 2 * K * c ≤ 1 / 2)
    (hsmallQ : 32 * K ^ 2 * c / r₀ ^ 2 ≤ 1)
    (hsmallD : 8 * K ^ 2 * c / r₀ ≤ 1)
    (J : ℕ) (hJ : 1 ≤ J) {X : FormalPoint S}
    (hX : X ∈ formalRoom S (ρ₀ / 8) η₀) {u h : ℂ}
    (hu : ‖u‖ ≤ r₀ / 4) (hh : ‖h‖ ≤ c / J) :
    ‖formalTransformPartial S J X u h - formalTransformPartial S J X 0 h - u‖ ≤ ‖u‖ ^ 2 ∧
      ‖deriv (fun u' => formalTransformPartial S J X u' h) u‖ ≤ 2 := by
  let q : ℝ := K * c
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq : q ≤ 1 / 2 := by
    dsimp [q]
    nlinarith
  have hX' : X ∈ formalRoom S (ρ₀ / 4) η₀ := formalRoom_mono S (by linarith) hX
  let Cq : ℝ := 16 / r₀ ^ 2 * ‖u‖ ^ 2
  have hCq : 0 ≤ Cq := by dsimp [Cq]; positivity
  have hquadTerm : ∀ i ∈ Finset.range (J - 1),
      ‖(formalTransform S (i + 1) X u - formalTransform S (i + 1) X 0) * h ^ (i + 1)‖ ≤
        Cq * (K * q ^ (i + 1)) := by
    intro i hi
    have hi' : i + 1 < J := by
      rw [Finset.mem_range] at hi
      omega
    have hdiff := formalTransform_sub_const_quadratic S hρ₀ hρS hρ1 hη₀ hηS
      hr₀ hr₀S hcoeff (i + 1) (by omega) hX' hu
    have hpowIdx : (i + 1) + 1 = i + 2 := by omega
    have hpow : ‖h‖ ^ (i + 1) ≤ (c / J) ^ (i + 1) :=
      pow_le_pow_left₀ (norm_nonneg h) hh _
    have hgevrey := gevrey_factorial_geom (le_of_lt hK) hc.le hJ hi'
    have hdiff' : ‖formalTransform S (i + 1) X u - formalTransform S (i + 1) X 0‖ ≤
        Cq * (K ^ (i + 2) * ((i + 1).factorial : ℝ)) := by
      calc
        ‖formalTransform S (i + 1) X u - formalTransform S (i + 1) X 0‖ ≤
            16 / r₀ ^ 2 * (K ^ ((i + 1) + 1) * ((i + 1).factorial : ℝ)) * ‖u‖ ^ 2 := hdiff
        _ = Cq * (K ^ (i + 2) * ((i + 1).factorial : ℝ)) := by
          rw [hpowIdx]
          simp only [Cq]
          ring
    have hCK : 0 ≤ Cq * (K ^ (i + 2) * ((i + 1).factorial : ℝ)) := by positivity
    rw [norm_mul, norm_pow]
    calc
      ‖formalTransform S (i + 1) X u - formalTransform S (i + 1) X 0‖ * ‖h‖ ^ (i + 1) ≤
          (Cq * (K ^ (i + 2) * ((i + 1).factorial : ℝ))) * (c / J) ^ (i + 1) :=
        mul_le_mul hdiff' hpow (pow_nonneg (norm_nonneg _) _) hCK
      _ ≤ Cq * (K * q ^ (i + 1)) := by
        have hgevrey' : K ^ (i + 2) * ((i + 1).factorial : ℝ) * (c / J) ^ (i + 1) ≤
            K * (K * c) ^ (i + 1) := by
          simpa [hpowIdx] using hgevrey
        have hscaled := mul_le_mul_of_nonneg_left hgevrey' hCq
        simpa [q, mul_assoc, mul_left_comm, mul_comm] using hscaled
  have hpartialSum :
      ‖∑ i ∈ Finset.range (J - 1),
          (formalTransform S (i + 1) X u - formalTransform S (i + 1) X 0) * h ^ (i + 1)‖ ≤
        ‖u‖ ^ 2 := by
    calc
      _ ≤ ∑ i ∈ Finset.range (J - 1),
          ‖(formalTransform S (i + 1) X u - formalTransform S (i + 1) X 0) * h ^ (i + 1)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (J - 1), Cq * (K * q ^ (i + 1)) :=
        Finset.sum_le_sum fun i hi => hquadTerm i hi
      _ = (Cq * K) * ∑ i ∈ Finset.range (J - 1), q ^ (i + 1) := by
        calc
          _ = ∑ i ∈ Finset.range (J - 1), (Cq * K) * q ^ (i + 1) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
          _ = (Cq * K) * ∑ i ∈ Finset.range (J - 1), q ^ (i + 1) := by
            rw [Finset.mul_sum]
      _ ≤ (Cq * K) * (2 * q) := by
        gcongr
        exact sum_shifted_geom_le_two_mul hq0 hq (J - 1)
      _ ≤ ‖u‖ ^ 2 := by
        have hu2 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg ‖u‖
        calc
          (Cq * K) * (2 * q) = (32 * K ^ 2 * c / r₀ ^ 2) * ‖u‖ ^ 2 := by
            dsimp [Cq, q]
            ring
          _ ≤ ‖u‖ ^ 2 := by
            calc
              (32 * K ^ 2 * c / r₀ ^ 2) * ‖u‖ ^ 2 ≤ 1 * ‖u‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hsmallQ hu2
              _ = ‖u‖ ^ 2 := by ring
  have hpartialEq := formalTransformPartial_sub_eq_tail S J hJ X u h
  have hpartial :
      ‖formalTransformPartial S J X u h - formalTransformPartial S J X 0 h - u‖ ≤ ‖u‖ ^ 2 := by
    rw [hpartialEq]
    exact hpartialSum
  have hdiff : ∀ j ∈ Finset.range J, DifferentiableAt ℂ (formalTransform S j X) u := by
    intro j hj
    have hdf := formalTransform_differentiableOn_fiber S hρ₀ hρS hρ1 hη₀ hηS
      hr₀ hr₀S j hX'
    have huBall : u ∈ ball (0 : ℂ) (r₀ / 2) := by
      rw [mem_ball_zero_iff]
      linarith
    exact hdf.differentiableAt (isOpen_ball.mem_nhds huBall)
  have hderivEq := deriv_formalTransformPartial S J X u h hdiff
  have hJ' : (J - 1) + 1 = J := Nat.sub_add_cancel hJ
  have hzeroDeriv : deriv (formalTransform S 0 X) u = 1 := by
    have hfun : formalTransform S 0 X = fun v : ℂ => v := by
      funext v
      exact formalTransform_zero S X v
    rw [hfun]
    simp
  have hderivSum :
      (∑ j ∈ Finset.range J, deriv (formalTransform S j X) u * h ^ j) =
        1 + ∑ i ∈ Finset.range (J - 1), deriv (formalTransform S (i + 1) X) u * h ^ (i + 1) := by
    rw [← hJ', Finset.sum_range_succ']
    simp [hzeroDeriv, add_comm]
  have hderivTerm : ∀ i ∈ Finset.range (J - 1),
      ‖deriv (formalTransform S (i + 1) X) u * h ^ (i + 1)‖ ≤
        (4 / r₀ * K) * q ^ (i + 1) := by
    intro i hi
    have hi' : i + 1 < J := by rw [Finset.mem_range] at hi; omega
    have hD := formalTransform_fiber_deriv_bound S hρ₀ hρS hρ1 hη₀ hηS
      hr₀ hr₀S (le_of_lt hK) hcoeff (i + 1) hX hu
    have hpow : ‖h‖ ^ (i + 1) ≤ (c / J) ^ (i + 1) :=
      pow_le_pow_left₀ (norm_nonneg h) hh _
    have hgevrey := gevrey_factorial_geom (le_of_lt hK) hc.le hJ hi'
    have hgevrey' : K ^ (i + 2) * ((i + 1).factorial : ℝ) * (c / J) ^ (i + 1) ≤
        K * (K * c) ^ (i + 1) := by
      simpa [show (i + 1) + 1 = i + 2 by omega] using hgevrey
    rw [norm_mul, norm_pow]
    calc
      ‖deriv (formalTransform S (i + 1) X) u‖ * ‖h‖ ^ (i + 1) ≤
          (4 / r₀ * (K ^ (i + 2) * ((i + 1).factorial : ℝ))) * (c / J) ^ (i + 1) := by
        exact mul_le_mul (hD) hpow (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ ≤ (4 / r₀ * K) * q ^ (i + 1) := by
        have hscaled := mul_le_mul_of_nonneg_left hgevrey' (by positivity : 0 ≤ 4 / r₀)
        simpa [q, mul_assoc, mul_left_comm, mul_comm] using hscaled
  have hderivTail :
      ‖∑ i ∈ Finset.range (J - 1),
        deriv (formalTransform S (i + 1) X) u * h ^ (i + 1)‖ ≤ 1 := by
    calc
      _ ≤ ∑ i ∈ Finset.range (J - 1),
        ‖deriv (formalTransform S (i + 1) X) u * h ^ (i + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (J - 1), (4 / r₀ * K) * q ^ (i + 1) :=
        Finset.sum_le_sum fun i hi => hderivTerm i hi
      _ = (4 / r₀ * K) * ∑ i ∈ Finset.range (J - 1), q ^ (i + 1) := by
        rw [Finset.mul_sum]
      _ ≤ (4 / r₀ * K) * (2 * q) := by
        gcongr
        exact sum_shifted_geom_le_two_mul hq0 hq (J - 1)
      _ ≤ 1 := by
        have heq : (4 / r₀ * K) * (2 * q) = 8 * K ^ 2 * c / r₀ := by
          dsimp [q]
          ring
        rw [heq]
        exact hsmallD
  have hderivFinal : ‖deriv (fun u' => formalTransformPartial S J X u' h) u‖ ≤ 2 := by
    rw [hderivEq, hderivSum]
    calc
      ‖1 + ∑ i ∈ Finset.range (J - 1),
          deriv (formalTransform S (i + 1) X) u * h ^ (i + 1)‖ ≤
        ‖(1 : ℂ)‖ + ‖∑ i ∈ Finset.range (J - 1),
          deriv (formalTransform S (i + 1) X) u * h ^ (i + 1)‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add (by norm_num) hderivTail
      _ = 2 := by norm_num
  exact ⟨hpartial, hderivFinal⟩

private theorem formalTransformPartial_outer_state_bound (S : AdditiveASpec)
    {ρ₀ η₀ r₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρS : ρ₀ ≤ S.profileRadius)
    (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀) (hηS : η₀ ≤ S.parameterRadius)
    (hr₀ : 0 < r₀) (hr₀S : r₀ ≤ S.stateRadius / 8) {K c : ℝ}
    (hK : 0 < K) (hc : 0 < c)
    (hcoeff : ∀ j : ℕ, ∀ X ∈ formalRoom S (ρ₀ / 4) η₀, ∀ v : ℂ, ‖v‖ < r₀ / 2 →
      ‖formalTransform S j X v‖ ≤ K ^ (j + 1) * (j.factorial : ℝ))
    (hgeom : 3 * K * c ≤ 1 / 2) (hstate : 6 * K ^ 2 * c ≤ S.stateRadius / 4)
    (J : ℕ) (hJ : 1 ≤ J) {X : FormalPoint S}
    (hX : X ∈ formalRoom S (ρ₀ / 8) η₀) {u h : ℂ}
    (hu : ‖u‖ < r₀ / 2) (hh : ‖h‖ ≤ 3 * c / J) :
    ‖formalTransformPartial S J X u h‖ < S.stateRadius := by
  let q : ℝ := 3 * K * c
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq : q ≤ 1 / 2 := by dsimp [q]; exact hgeom
  have hX4 : X ∈ formalRoom S (ρ₀ / 4) η₀ := formalRoom_mono S (by linarith) hX
  have hdecomp := formalTransformPartial_eq_head_tail S J hJ X u h
  have htail :
      ‖∑ i ∈ Finset.range (J - 1), formalTransform S (i + 1) X u * h ^ (i + 1)‖ ≤
        6 * K ^ 2 * c := by
    calc
      _ ≤ ∑ i ∈ Finset.range (J - 1),
          ‖formalTransform S (i + 1) X u * h ^ (i + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (J - 1), K * q ^ (i + 1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i + 1 < J := by rw [Finset.mem_range] at hi; omega
        have huG := hcoeff (i + 1) X hX4 u hu
        rw [norm_mul, norm_pow]
        calc
          ‖formalTransform S (i + 1) X u‖ * ‖h‖ ^ (i + 1) ≤
              (K ^ (i + 2) * ((i + 1).factorial : ℝ)) * (3 * c / J) ^ (i + 1) :=
            mul_le_mul huG (pow_le_pow_left₀ (norm_nonneg h) hh _)
              (pow_nonneg (norm_nonneg _) _) (by positivity)
          _ ≤ K * q ^ (i + 1) := by
            have hG := gevrey_factorial_geom (K := K) (c := 3 * c)
              (j := i + 1) (J := J) hK.le (by positivity) hJ hi'
            calc
              _ ≤ K * (K * (3 * c)) ^ (i + 1) := hG
              _ = K * q ^ (i + 1) := by dsimp [q]; ring
      _ ≤ K * (2 * q) := by
        calc
          ∑ i ∈ Finset.range (J - 1), K * q ^ (i + 1) =
              K * ∑ i ∈ Finset.range (J - 1), q ^ (i + 1) := by rw [Finset.mul_sum]
          _ ≤ K * (2 * q) :=
            mul_le_mul_of_nonneg_left (sum_shifted_geom_le_two_mul hq0 hq (J - 1)) hK.le
      _ = 6 * K ^ 2 * c := by dsimp [q]; ring
  rw [hdecomp]
  calc
    ‖u + ∑ i ∈ Finset.range (J - 1), formalTransform S (i + 1) X u * h ^ (i + 1)‖ ≤
        ‖u‖ + ‖∑ i ∈ Finset.range (J - 1), formalTransform S (i + 1) X u * h ^ (i + 1)‖ :=
      norm_add_le _ _
    _ ≤ r₀ / 2 + 6 * K ^ 2 * c := add_le_add hu.le htail
    _ ≤ S.stateRadius / 16 + S.stateRadius / 4 := by nlinarith [hr₀S, hstate]
    _ < S.stateRadius := by nlinarith [S.stateRadius_positive]

set_option maxHeartbeats 4000000 in
private theorem formalTransformResidual_uniform_bound (S : AdditiveASpec)
    {ρ₀ η₀ r₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρS : ρ₀ ≤ S.profileRadius)
    (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀) (hηS : η₀ ≤ S.parameterRadius)
    (hr₀ : 0 < r₀) (hr₀S : r₀ ≤ S.stateRadius / 8) {K Ks c : ℝ}
    (hK : 0 < K) (hKs : 0 < Ks) (hc : 0 < c) (hc1 : c ≤ 1)
    (hcoeff : ∀ j : ℕ, ∀ X ∈ formalRoom S (ρ₀ / 4) η₀, ∀ v : ℂ, ‖v‖ < r₀ / 2 →
      ‖formalTransform S j X v‖ ≤ K ^ (j + 1) * (j.factorial : ℝ))
    (hslope : ∀ j : ℕ, ∀ X ∈ formalRoom S (ρ₀ / 2) η₀,
      ‖formalSlope S j X‖ ≤ Ks ^ (j + 1) * (j.factorial : ℝ))
    (hgeom : 4 * K * c ≤ 1 / 2) (hgeomS : 2 * Ks * c ≤ 1 / 2)
    (hsmallQ2 : 64 * K ^ 2 * c / r₀ ^ 2 ≤ 1)
    (hstate : 6 * K ^ 2 * c ≤ S.stateRadius / 4)
    (hderivSmall : 16 * K ^ 2 * c / r₀ ≤ 1)
    (J : ℕ) (hJ : 1 ≤ J) {X : FormalPoint S}
    (hX : X ∈ formalRoom S (ρ₀ / 8) η₀) {u h : ℂ}
    (hu : ‖u‖ ≤ r₀ / 4) (hh : ‖h‖ ≤ 2 * c / J) :
    ‖formalTransformResidual S J X u h‖ ≤
      1 + 8 * profileWeightSum S.slow * K + 4 * K + r₀ +
        2 * Ks * r₀ + r₀ / 2 + 12 * K ^ 2 + S.stateRadius / 2 + 2 * S.field.bound ∧
      ‖formalTransformPartial S J X u h‖ < S.stateRadius := by
  let W := profileWeightSum S.slow
  let q : ℝ := 3 * K * c
  let q₂ : ℝ := 2 * K * c
  let qS : ℝ := 2 * Ks * c
  have hW : 0 ≤ W := by dsimp [W, profileWeightSum]; positivity
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq : q ≤ 1 / 2 := by dsimp [q]; nlinarith [hgeom]
  have hq₂0 : 0 ≤ q₂ := by dsimp [q₂]; positivity
  have hq₂ : q₂ ≤ 1 / 2 := by dsimp [q₂]; nlinarith [hgeom]
  have hqS0 : 0 ≤ qS := by dsimp [qS]; positivity
  have hqS : qS ≤ 1 / 2 := by dsimp [qS]; exact hgeomS
  have hJpos : (0 : ℝ) < J := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hX4 : X ∈ formalRoom S (ρ₀ / 4) η₀ := formalRoom_mono S (by linarith) hX
  have hX2 : X ∈ formalRoom S (ρ₀ / 2) η₀ := formalRoom_mono S (by linarith) hX
  have huSmall : ‖u‖ < S.stateRadius / 4 := by
    have : r₀ / 4 ≤ S.stateRadius / 32 := by nlinarith [hr₀S]
    nlinarith [S.stateRadius_positive]
  have hthreeh : ‖h‖ ≤ 3 * c / J := by
    have hcJ : 2 * c / J ≤ 3 * c / J := by
      exact (div_le_div_iff_of_pos_right hJpos).2 (by nlinarith [hc])
    calc
      ‖h‖ ≤ 2 * c / J := hh
      _ ≤ 3 * c / J := hcJ
  have hPdecomp := formalTransformPartial_eq_head_tail S J hJ X u h
  have hPtail :
      ‖∑ i ∈ Finset.range (J - 1), formalTransform S (i + 1) X u * h ^ (i + 1)‖ ≤
        6 * K ^ 2 * c := by
    calc
      _ ≤ ∑ i ∈ Finset.range (J - 1),
          ‖formalTransform S (i + 1) X u * h ^ (i + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (J - 1), K * q ^ (i + 1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i + 1 < J := by rw [Finset.mem_range] at hi; omega
        have huG := hcoeff (i + 1) X hX4 u (by linarith)
        rw [norm_mul, norm_pow]
        calc
          ‖formalTransform S (i + 1) X u‖ * ‖h‖ ^ (i + 1) ≤
              (K ^ (i + 2) * ((i + 1).factorial : ℝ)) * (3 * c / J) ^ (i + 1) :=
            mul_le_mul huG (pow_le_pow_left₀ (norm_nonneg h) hthreeh _) (pow_nonneg (norm_nonneg _) _) (by positivity)
          _ ≤ K * q ^ (i + 1) := by
            have hG' : K ^ (i + 2) * ((i + 1).factorial : ℝ) * (3 * c / J) ^ (i + 1) ≤
                K * (K * (3 * c)) ^ (i + 1) := by
              exact gevrey_factorial_geom (K := K) (c := 3 * c) (j := i + 1) (J := J)
                (le_of_lt hK) (by positivity) hJ hi'
            have : K * (K * (3 * c)) ^ (i + 1) = K * q ^ (i + 1) := by
              dsimp [q]
              ring
            calc
              K ^ (i + 2) * ((i + 1).factorial : ℝ) * (3 * c / J) ^ (i + 1) ≤
                  K * (K * (3 * c)) ^ (i + 1) := hG'
              _ = K * q ^ (i + 1) := this
      _ ≤ K * (2 * q) := by
        calc
          ∑ i ∈ Finset.range (J - 1), K * q ^ (i + 1) =
              K * ∑ i ∈ Finset.range (J - 1), q ^ (i + 1) := by rw [Finset.mul_sum]
          _ ≤ K * (2 * q) := mul_le_mul_of_nonneg_left
            (sum_shifted_geom_le_two_mul hq0 hq (J - 1)) hK.le
      _ = 6 * K ^ 2 * c := by dsimp [q]; ring
  have hPnorm : ‖formalTransformPartial S J X u h‖ ≤ r₀ / 4 + 6 * K ^ 2 * c := by
    rw [hPdecomp]
    calc
      ‖u + ∑ i ∈ Finset.range (J - 1), formalTransform S (i + 1) X u * h ^ (i + 1)‖ ≤
          ‖u‖ + ‖∑ i ∈ Finset.range (J - 1), formalTransform S (i + 1) X u * h ^ (i + 1)‖ :=
        norm_add_le _ _
      _ ≤ r₀ / 4 + 6 * K ^ 2 * c := add_le_add hu hPtail
  have hPstate : ‖formalTransformPartial S J X u h‖ < S.stateRadius := by
    calc
      ‖formalTransformPartial S J X u h‖ ≤ r₀ / 4 + 6 * K ^ 2 * c := hPnorm
      _ ≤ S.stateRadius / 32 + S.stateRadius / 4 := by nlinarith [hr₀S, hstate]
      _ < S.stateRadius := by nlinarith [S.stateRadius_positive]
  have hgeom' : 2 * K * (2 * c) ≤ 1 / 2 := by nlinarith [hgeom]
  have hsmallQ' : 32 * K ^ 2 * (2 * c) / r₀ ^ 2 ≤ 1 := by
    calc
      32 * K ^ 2 * (2 * c) / r₀ ^ 2 = 64 * K ^ 2 * c / r₀ ^ 2 := by ring
      _ ≤ 1 := hsmallQ2
  have hderivSmall' : 8 * K ^ 2 * (2 * c) / r₀ ≤ 1 := by
    calc
      8 * K ^ 2 * (2 * c) / r₀ = 16 * K ^ 2 * c / r₀ := by ring
      _ ≤ 1 := hderivSmall
  have hPctrl := formalTransformPartial_small_bounds S hρ₀ hρS hρ1 hη₀ hηS hr₀ hr₀S
    (K := K) (c := 2 * c) hK (by positivity) hcoeff hgeom' hsmallQ' hderivSmall' J hJ hX hu hh
  have hPderiv : ‖deriv (fun u' => formalTransformPartial S J X u' h) u‖ ≤ 2 := hPctrl.2
  have hSlopeTrunc : ‖formalSlopeTrunc S J X h‖ ≤ 2 * Ks := by
    unfold formalSlopeTrunc
    calc
      ‖∑ i ∈ Finset.range J, formalSlope S i X * h ^ i‖ ≤
          ∑ i ∈ Finset.range J, ‖formalSlope S i X * h ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range J, Ks * qS ^ i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i < J := Finset.mem_range.mp hi
        have hs := hslope i X hX2
        rw [norm_mul, norm_pow]
        calc
          ‖formalSlope S i X‖ * ‖h‖ ^ i ≤ (Ks ^ (i + 1) * (i.factorial : ℝ)) * (2 * c / J) ^ i :=
            mul_le_mul hs (pow_le_pow_left₀ (norm_nonneg h) (by nlinarith [hh]) _) (pow_nonneg (norm_nonneg _) _) (by positivity)
          _ ≤ Ks * qS ^ i := by
            have hG' : Ks ^ (i + 1) * (i.factorial : ℝ) * (2 * c / J) ^ i ≤
                Ks * (Ks * (2 * c)) ^ i := by
                exact gevrey_factorial_geom (K := Ks) (c := 2 * c) (j := i) (J := J)
                  (le_of_lt hKs) (by positivity) hJ hi'
            have : Ks * (Ks * (2 * c)) ^ i = Ks * qS ^ i := by dsimp [qS]; ring
            calc
              Ks ^ (i + 1) * (i.factorial : ℝ) * (2 * c / J) ^ i ≤
                  Ks * (Ks * (2 * c)) ^ i := hG'
              _ = Ks * qS ^ i := this
      _ ≤ Ks * 2 := by
        have hsum := sum_geom_le_two hqS0 hqS J
        calc
          ∑ i ∈ Finset.range J, Ks * qS ^ i = Ks * ∑ i ∈ Finset.range J, qS ^ i := by
            calc
              _ = ∑ i ∈ Finset.range J, Ks * qS ^ i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                ring
              _ = _ := by rw [Finset.mul_sum]
          _ ≤ Ks * 2 := mul_le_mul_of_nonneg_left hsum hKs.le
      _ = 2 * Ks := by ring
  have hWn : 0 ≤ W := hW
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hrecip : (1 : ℝ) / (J : ℝ) ≤ 1 := by
    calc
      1 / (J : ℝ) ≤ 1 / 1 := one_div_le_one_div_of_le (by norm_num) hJ1
      _ = 1 := by norm_num
  have hcOverJ : c / J ≤ c := by
    calc
      c / J = c * (1 / J) := by ring
      _ ≤ c := mul_le_of_le_one_right hc.le hrecip
  have hEulerCoeff : ∀ j < J,
      ‖formalEuler S (fun Y' => formalTransform S j Y' u) X‖ ≤
        2 * W * (K ^ (j + 1) * (j.factorial : ℝ)) := by
    intro j hj
    obtain ⟨han, _⟩ := formal_transform_analytic S hρ₀ hρS hρ1 hη₀ hηS j
    have hAn : AnalyticOnNhd ℂ (fun Y' => formalTransform S j Y' u)
        (formalRoom S (ρ₀ / 4) η₀) := by
      intro Y' hY'
      have hquarter : ρ₀ / 4 ≤ ρ₀ := by nlinarith [hρ₀]
      have hY'' := formalRoom_mono S hquarter hY'
      have hpair := han (Y', u) ⟨hY'', by
        rw [mem_ball_zero_iff]
        exact huSmall⟩
      have hmap : AnalyticAt ℂ (fun Y'' : FormalPoint S => (Y'', u)) Y' :=
        analyticAt_id.prod analyticAt_const
      exact hpair.comp_of_eq hmap rfl
    have hM : ∀ Y' ∈ formalRoom S (ρ₀ / 4) η₀,
        ‖formalTransform S j Y' u‖ ≤ K ^ (j + 1) * (j.factorial : ℝ) := by
      intro Y' hY'
      have huFiber : ‖u‖ < r₀ / 2 := by nlinarith [hu, hr₀]
      exact hcoeff j Y' hY' u huFiber
    have hδ : 0 < ρ₀ / 8 := by positivity
    have hδρ : ρ₀ / 8 ≤ ρ₀ / 4 := by linarith
    have hXδ : X ∈ formalRoom S (ρ₀ / 4 - ρ₀ / 8) η₀ := by
      rw [show ρ₀ / 4 - ρ₀ / 8 = ρ₀ / 8 by ring]
      exact hX
    have hE := formal_euler_cauchy S hδ hδρ hAn hM X hXδ
    calc
      ‖formalEuler S (fun Y' => formalTransform S j Y' u) X‖ ≤
          W * (ρ₀ / 4) * (K ^ (j + 1) * (j.factorial : ℝ)) / (ρ₀ / 8) := hE
      _ = 2 * W * (K ^ (j + 1) * (j.factorial : ℝ)) := by
        field_simp [ne_of_gt hρ₀]
        ring
  have hEulerSum :
      ‖∑ j ∈ Finset.range J, h ^ (j + 1) *
          (formalEuler S (fun Y' => formalTransform S j Y' u) X -
            (j : ℂ) * formalTransform S j X u)‖ ≤ 8 * W * K + 4 * K := by
    have hEulerPart :
        ‖∑ j ∈ Finset.range J, h ^ (j + 1) *
            formalEuler S (fun Y' => formalTransform S j Y' u) X‖ ≤ 8 * W * K * c := by
      calc
        _ ≤ ∑ j ∈ Finset.range J, ‖h ^ (j + 1) *
            formalEuler S (fun Y' => formalTransform S j Y' u) X‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range J, (2 * c / J) * (2 * W * K * q₂ ^ j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' : j < J := Finset.mem_range.mp hj
          have hG := gevrey_factorial_geom (K := K) (c := 2 * c) (j := j) (J := J)
            hK.le (by positivity) hJ hj'
          have hE := hEulerCoeff j hj'
          rw [norm_mul, norm_pow]
          have hhpow : ‖h‖ ^ (j + 1) ≤ (2 * c / J) * (2 * c / J) ^ j := by
            calc
              ‖h‖ ^ (j + 1) ≤ (2 * c / J) ^ (j + 1) :=
                pow_le_pow_left₀ (norm_nonneg h) hh (j + 1)
              _ = (2 * c / J) * (2 * c / J) ^ j := by rw [pow_succ]; ring
          have hG' : K ^ (j + 1) * (j.factorial : ℝ) * (2 * c / J) ^ j ≤ K * q₂ ^ j := by
            calc
              _ ≤ K * (K * (2 * c)) ^ j := hG
              _ = K * q₂ ^ j := by dsimp [q₂]; ring
          calc
            ‖h‖ ^ (j + 1) * ‖formalEuler S (fun Y' => formalTransform S j Y' u) X‖ ≤
                (2 * c / J) * (2 * c / J) ^ j * (2 * W * (K ^ (j + 1) * (j.factorial : ℝ)) ) :=
              mul_le_mul hhpow hE (norm_nonneg _) (by positivity)
            _ = (2 * c / J) * (2 * W) *
                ((K ^ (j + 1) * (j.factorial : ℝ)) * (2 * c / J) ^ j) := by ring
            _ ≤ (2 * c / J) * (2 * W) * (K * q₂ ^ j) :=
              mul_le_mul_of_nonneg_left hG' (by positivity)
            _ = (2 * c / J) * (2 * W * K * q₂ ^ j) := by ring
        _ ≤ (2 * c / J) * (2 * W * K * 2) := by
          have hsum := sum_geom_le_two hq₂0 hq₂ J
          have hcoef : 0 ≤ (2 * c / J) * (2 * W * K) := by positivity
          calc
            ∑ j ∈ Finset.range J, (2 * c / J) * (2 * W * K * q₂ ^ j) =
                ((2 * c / J) * (2 * W * K)) * ∑ j ∈ Finset.range J, q₂ ^ j := by
              calc
                _ = ∑ j ∈ Finset.range J, ((2 * c / J) * (2 * W * K)) * q₂ ^ j := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  ring
                _ = _ := by rw [Finset.mul_sum]
            _ ≤ ((2 * c / J) * (2 * W * K)) * 2 :=
              mul_le_mul_of_nonneg_left hsum hcoef
            _ = (2 * c / J) * (2 * W * K * 2) := by ring
        _ ≤ 8 * W * K * c := by
          calc
            ((2 * c / J) * (2 * W * K * 2)) = 8 * W * K * (c / J) := by ring
            _ ≤ 8 * W * K * c := mul_le_mul_of_nonneg_left hcOverJ (by positivity)
    have hjPart :
        ‖∑ j ∈ Finset.range J, h ^ (j + 1) * ((j : ℂ) * formalTransform S j X u)‖ ≤ 4 * K * c := by
      calc
        _ ≤ ∑ j ∈ Finset.range J, ‖h ^ (j + 1) * ((j : ℂ) * formalTransform S j X u)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range J, 2 * c * K * q₂ ^ j := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' : j < J := Finset.mem_range.mp hj
          have hG := gevrey_factorial_geom (K := K) (c := 2 * c) (j := j) (J := J)
            hK.le (by positivity) hJ hj'
          have hT := hcoeff j X hX4 u (by linarith)
          have hjJ : (j : ℝ) ≤ J := by exact_mod_cast Nat.le_of_lt hj'
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
          have hhpow : ‖h‖ ^ (j + 1) ≤ (2 * c / J) * (2 * c / J) ^ j := by
            calc
              ‖h‖ ^ (j + 1) ≤ (2 * c / J) ^ (j + 1) :=
                pow_le_pow_left₀ (norm_nonneg h) hh (j + 1)
              _ = (2 * c / J) * (2 * c / J) ^ j := by rw [pow_succ]; ring
          have hG' : K ^ (j + 1) * (j.factorial : ℝ) * (2 * c / J) ^ j ≤ K * q₂ ^ j := by
            calc
              _ ≤ K * (K * (2 * c)) ^ j := hG
              _ = K * q₂ ^ j := by dsimp [q₂]; ring
          have hJnonneg : (0 : ℝ) ≤ J := hJpos.le
          have hjDiv : (j : ℝ) / J ≤ 1 := by
            exact div_le_one_of_le₀ hjJ hJnonneg
          calc
            ‖h‖ ^ (j + 1) * ((j : ℝ) * ‖formalTransform S j X u‖) ≤
                ((2 * c / J) * (2 * c / J) ^ j) * ((j : ℝ) * (K ^ (j + 1) * (j.factorial : ℝ))) := by
              have hjnonneg : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
              exact mul_le_mul hhpow (mul_le_mul_of_nonneg_left hT hjnonneg)
                (mul_nonneg hjnonneg (norm_nonneg _)) (by positivity)
            _ = ((2 * c / J) * (j : ℝ)) *
                ((K ^ (j + 1) * (j.factorial : ℝ)) * (2 * c / J) ^ j) := by ring
            _ ≤ ((2 * c / J) * (j : ℝ)) * (K * q₂ ^ j) :=
              mul_le_mul_of_nonneg_left hG' (by positivity)
            _ = (2 * c * K * q₂ ^ j) * ((j : ℝ) / J) := by
              field_simp [ne_of_gt hJpos]
            _ ≤ 2 * c * K * q₂ ^ j := by
              calc
                (2 * c * K * q₂ ^ j) * ((j : ℝ) / J) ≤
                    (2 * c * K * q₂ ^ j) * 1 :=
                  mul_le_mul_of_nonneg_left hjDiv (by positivity)
                _ = 2 * c * K * q₂ ^ j := by ring
        _ ≤ 4 * K * c := by
          calc
            ∑ j ∈ Finset.range J, 2 * c * K * q₂ ^ j =
                (2 * c * K) * ∑ j ∈ Finset.range J, q₂ ^ j := by rw [Finset.mul_sum]
            _ ≤ (2 * c * K) * 2 := by
              exact mul_le_mul_of_nonneg_left (sum_geom_le_two hq₂0 hq₂ J) (by positivity)
            _ = 4 * K * c := by ring
    have hfirst :
        (∑ j ∈ Finset.range J, h ^ (j + 1) *
            (formalEuler S (fun Y' => formalTransform S j Y' u) X -
              (j : ℂ) * formalTransform S j X u)) =
          (∑ j ∈ Finset.range J, h ^ (j + 1) *
              formalEuler S (fun Y' => formalTransform S j Y' u) X) -
            ∑ j ∈ Finset.range J, h ^ (j + 1) * ((j : ℂ) * formalTransform S j X u) := by
      calc
        _ = ∑ j ∈ Finset.range J,
            (h ^ (j + 1) * formalEuler S (fun Y' => formalTransform S j Y' u) X -
              h ^ (j + 1) * ((j : ℂ) * formalTransform S j X u)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        _ = _ := by
          simpa only [Finset.sum_sub_distrib]
    rw [hfirst]
    calc
      _ ≤ ‖∑ j ∈ Finset.range J, h ^ (j + 1) *
          formalEuler S (fun Y' => formalTransform S j Y' u) X‖ +
          ‖∑ j ∈ Finset.range J, h ^ (j + 1) * ((j : ℂ) * formalTransform S j X u)‖ := by
        exact norm_sub_le
          (∑ j ∈ Finset.range J, h ^ (j + 1) *
            formalEuler S (fun Y' => formalTransform S j Y' u) X)
          (∑ j ∈ Finset.range J, h ^ (j + 1) * ((j : ℂ) * formalTransform S j X u))
      _ ≤ 8 * W * K + 4 * K := by
          have hEulerSmall : 8 * W * K * c ≤ 8 * W * K := by
            calc
              8 * W * K * c = (8 * W * K) * c := by ring
              _ ≤ (8 * W * K) * 1 := mul_le_mul_of_nonneg_left hc1 (by positivity)
              _ = 8 * W * K := by ring
          have hSlopeSmall : 4 * K * c ≤ 4 * K := by
            calc
              4 * K * c = (4 * K) * c := by ring
              _ ≤ (4 * K) * 1 := mul_le_mul_of_nonneg_left hc1 (by positivity)
              _ = 4 * K := by ring
          exact le_trans (add_le_add hEulerPart hjPart)
            (add_le_add hEulerSmall hSlopeSmall)
  have hDiag : ‖formalDiagonal S X‖ ≤ 2 :=
    formalDiagonal_norm_le_two S (by nlinarith [hρ1]) hX
  have hhTwo : ‖h‖ ≤ 2 := by
    calc
      ‖h‖ ≤ 2 * c / J := hh
      _ ≤ 2 := by
        calc
          2 * c / J = 2 * (c / J) := by ring
          _ ≤ 2 * c := mul_le_mul_of_nonneg_left hcOverJ (by norm_num)
          _ ≤ 2 := by nlinarith [hc1]
  have hdiagSlope :
      ‖formalDiagonal S X + h * formalSlopeTrunc S J X h‖ ≤ 2 + 4 * Ks := by
    calc
      _ ≤ ‖formalDiagonal S X‖ + ‖h‖ * ‖formalSlopeTrunc S J X h‖ := by
        simpa [norm_mul] using norm_add_le (formalDiagonal S X)
          (h * formalSlopeTrunc S J X h)
      _ ≤ 2 + 4 * Ks := by
        calc
          ‖formalDiagonal S X‖ + ‖h‖ * ‖formalSlopeTrunc S J X h‖ ≤
              2 + 2 * (2 * Ks) := add_le_add hDiag
                (mul_le_mul hhTwo hSlopeTrunc (norm_nonneg _) (by positivity))
          _ = 2 + 4 * Ks := by ring
  have huDeriv : ‖u * deriv (fun u' => formalTransformPartial S J X u' h) u‖ ≤ r₀ / 2 := by
    rw [norm_mul]
    calc
      ‖u‖ * ‖deriv (fun u' => formalTransformPartial S J X u' h) u‖ ≤
          (r₀ / 4) * 2 := mul_le_mul hu hPderiv (norm_nonneg _) (by positivity)
      _ = r₀ / 2 := by ring
  have hdiagTerm :
      ‖(formalDiagonal S X + h * formalSlopeTrunc S J X h) *
          (u * deriv (fun u' => formalTransformPartial S J X u' h) u)‖ ≤ r₀ + 2 * Ks * r₀ := by
    rw [norm_mul]
    calc
      ‖formalDiagonal S X + h * formalSlopeTrunc S J X h‖ *
          ‖u * deriv (fun u' => formalTransformPartial S J X u' h) u‖ ≤
          (2 + 4 * Ks) * (r₀ / 2) :=
        mul_le_mul hdiagSlope huDeriv (norm_nonneg _) (by positivity)
      _ = r₀ + 2 * Ks * r₀ := by ring
  have hDiagPartial :
      ‖formalDiagonal S X * formalTransformPartial S J X u h‖ ≤ r₀ / 2 + 12 * K ^ 2 := by
    rw [norm_mul]
    calc
      ‖formalDiagonal S X‖ * ‖formalTransformPartial S J X u h‖ ≤
          2 * (r₀ / 4 + 6 * K ^ 2 * c) :=
        mul_le_mul hDiag hPnorm (norm_nonneg _) (by positivity)
      _ ≤ r₀ / 2 + 12 * K ^ 2 := by nlinarith [hc1]
  have hfieldP : ‖formalField S X (formalTransformPartial S J X u h)‖ ≤ S.field.bound :=
    formalField_bound_on_formalRoom S (by linarith [hρS]) hηS hX4 hPstate
  have hfieldTerm :
      ‖h * formalField S X (formalTransformPartial S J X u h)‖ ≤ 2 * S.field.bound := by
    rw [norm_mul]
    exact mul_le_mul hhTwo hfieldP (norm_nonneg _) (by positivity)
  let e : ℂ := ∑ j ∈ Finset.range J, h ^ (j + 1) *
    (formalEuler S (fun Y' => formalTransform S j Y' u) X -
      (j : ℂ) * formalTransform S j X u)
  let a : ℂ := (formalDiagonal S X + h * formalSlopeTrunc S J X h) *
    (u * deriv (fun u' => formalTransformPartial S J X u' h) u)
  let b : ℂ := formalDiagonal S X * formalTransformPartial S J X u h
  let f : ℂ := h * formalField S X (formalTransformPartial S J X u h)
  have he : ‖e‖ ≤ 8 * W * K + 4 * K := by dsimp [e]; exact hEulerSum
  have ha : ‖a‖ ≤ r₀ + 2 * Ks * r₀ := by dsimp [a]; exact hdiagTerm
  have hb : ‖b‖ ≤ r₀ / 2 + 12 * K ^ 2 := by dsimp [b]; exact hDiagPartial
  have hf : ‖f‖ ≤ 2 * S.field.bound := by dsimp [f]; exact hfieldTerm
  constructor
  · rw [formalTransformResidual]
    change ‖e + a - b - f‖ ≤ _
    calc
      ‖e + a - b - f‖ ≤ ‖e + a - b‖ + ‖f‖ := norm_sub_le (e + a - b) f
      _ ≤ (‖e + a‖ + ‖b‖) + ‖f‖ := by
        nlinarith [norm_sub_le (e + a) b]
      _ ≤ ((‖e‖ + ‖a‖) + ‖b‖) + ‖f‖ := by
        have h := norm_add_le e a
        nlinarith [h]
      _ ≤ ((8 * W * K + 4 * K) + (r₀ + 2 * Ks * r₀)) +
            (r₀ / 2 + 12 * K ^ 2) + 2 * S.field.bound :=
        add_le_add (add_le_add (add_le_add he ha) hb) hf
      _ ≤ 1 + 8 * profileWeightSum S.slow * K + 4 * K + r₀ +
            2 * Ks * r₀ + r₀ / 2 + 12 * K ^ 2 + S.stateRadius / 2 +
            2 * S.field.bound := by
        dsimp [W]
        nlinarith [S.stateRadius_positive]
  · exact hPstate

private theorem formalTransformResidual_analyticOn_u (S : AdditiveASpec)
    {ρ₀ η₀ r₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρS : ρ₀ ≤ S.profileRadius)
    (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀) (hηS : η₀ ≤ S.parameterRadius)
    (hr₀ : 0 < r₀) (hr₀S : r₀ ≤ S.stateRadius / 8) {K c : ℝ}
    (hK : 0 < K) (hc : 0 < c)
    (hcoeff : ∀ j : ℕ, ∀ X ∈ formalRoom S (ρ₀ / 4) η₀, ∀ v : ℂ, ‖v‖ < r₀ / 2 →
      ‖formalTransform S j X v‖ ≤ K ^ (j + 1) * (j.factorial : ℝ))
    (hgeom : 3 * K * c ≤ 1 / 2) (hstate : 6 * K ^ 2 * c ≤ S.stateRadius / 4)
    (J : ℕ) (hJ : 1 ≤ J) {X : FormalPoint S} (hX : X ∈ formalRoom S (ρ₀ / 8) η₀)
    (h : ℂ) (hh : ‖h‖ ≤ 2 * c / J) :
    AnalyticOnNhd ℂ (fun u => formalTransformResidual S J X u h) (ball 0 (r₀ / 2)) := by
  let V : Set ℂ := ball 0 (r₀ / 2)
  have hX0 : X ∈ formalRoom S ρ₀ η₀ := formalRoom_mono S (by linarith) hX
  have hthreeh : ‖h‖ ≤ 3 * c / J := by
    have hcJ : 2 * c / J ≤ 3 * c / J := by
      apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < J)).2
      nlinarith [hc]
    exact hh.trans hcJ
  have han := formal_transform_analytic S hρ₀ hρS hρ1 hη₀ hηS
  have hT : ∀ j : ℕ, AnalyticOnNhd ℂ (fun u => formalTransform S j X u) V := by
    intro j u hu
    have huState : ‖u‖ < S.stateRadius / 4 := by
      have hu' : ‖u‖ < r₀ / 2 := by simpa [V, mem_ball_zero_iff] using hu
      nlinarith [hu', hr₀S, S.stateRadius_positive]
    have hpair := (han j).1 (X, u) ⟨hX0, by simpa [mem_ball_zero_iff] using huState⟩
    have hmap : AnalyticAt ℂ (fun v : ℂ => (X, v)) u :=
      analyticAt_const.prod analyticAt_id
    exact hpair.comp_of_eq hmap rfl
  have hPartial : AnalyticOnNhd ℂ (fun u => formalTransformPartial S J X u h) V := by
    change AnalyticOnNhd ℂ (fun u =>
      ∑ j ∈ Finset.range J, formalTransform S j X u * h ^ j) V
    apply Finset.analyticOnNhd_fun_sum (Finset.range J)
    intro j hj
    exact (hT j).mul (analyticOnNhd_const (v := h ^ j))
  have hPartialDeriv :
      AnalyticOnNhd ℂ (fun u => deriv (fun u' => formalTransformPartial S J X u' h) u) V :=
    hPartial.deriv
  have hEuler : ∀ j : ℕ, AnalyticOnNhd ℂ
      (fun u => formalEuler S (fun Y' => formalTransform S j Y' u) X) V := by
    intro j u hu
    have huState : ‖u‖ < S.stateRadius / 4 := by
      have hu' : ‖u‖ < r₀ / 2 := by simpa [V, mem_ball_zero_iff] using hu
      nlinarith [hu', hr₀S, S.stateRadius_positive]
    have hEulerJoint := formalEuler_joint_analytic S (fun p : FormalPoint S × ℂ =>
      formalTransform S j p.1 p.2)
      ((formalRoom_isOpen_residual S ρ₀ η₀).prod isOpen_ball) (han j).1
    have hpair := hEulerJoint (X, u)
      ⟨hX0, by simpa [mem_ball_zero_iff] using huState⟩
    have hmap : AnalyticAt ℂ (fun v : ℂ => (X, v)) u :=
      analyticAt_const.prod analyticAt_id
    exact hpair.comp_of_eq hmap rfl
  have hEulerSum : AnalyticOnNhd ℂ
      (fun u => ∑ j ∈ Finset.range J, h ^ (j + 1) *
        formalEuler S (fun Y' => formalTransform S j Y' u) X) V := by
    apply Finset.analyticOnNhd_fun_sum (Finset.range J)
    intro j hj
    exact (analyticOnNhd_const (v := h ^ (j + 1))).mul (hEuler j)
  have hLinear : AnalyticOnNhd ℂ
      (fun u => formalDiagonal S X + h * formalSlopeTrunc S J X h) V :=
    analyticOnNhd_const
  have hInner : AnalyticOnNhd ℂ
      (fun u => u * deriv (fun u' => formalTransformPartial S J X u' h) u) V :=
    analyticOnNhd_id.mul hPartialDeriv
  have hDiagPartial : AnalyticOnNhd ℂ
      (fun u => formalDiagonal S X * formalTransformPartial S J X u h) V :=
    (analyticOnNhd_const (v := formalDiagonal S X)).mul hPartial
  have hField : AnalyticOnNhd ℂ (formalField S X) (ball 0 S.stateRadius) :=
    formalField_analyticOn_state S hρS hηS hX0
  have hFieldPartial : AnalyticOnNhd ℂ
      (fun u => formalField S X (formalTransformPartial S J X u h)) V := by
    intro u hu
    have hu' : ‖u‖ < r₀ / 2 := by simpa [V, mem_ball_zero_iff] using hu
    have hstateP := formalTransformPartial_outer_state_bound S hρ₀ hρS hρ1 hη₀ hηS
      hr₀ hr₀S hK hc hcoeff hgeom hstate J hJ hX hu' hthreeh
    have hPAt : AnalyticAt ℂ (fun v : ℂ => formalTransformPartial S J X v h) u :=
      hPartial u hu
    have hFAt := hField (formalTransformPartial S J X u h)
      (by simpa [mem_ball_zero_iff] using hstateP)
    exact hFAt.comp_of_eq hPAt rfl
  have hFieldTerm : AnalyticOnNhd ℂ
      (fun u => h * formalField S X (formalTransformPartial S J X u h)) V :=
    (analyticOnNhd_const (v := h)).mul hFieldPartial
  intro u hu
  have hE := hEulerSum u hu
  have hL := hLinear u hu
  have hI := hInner u hu
  have hD := hDiagPartial u hu
  have hF := hFieldTerm u hu
  change AnalyticAt ℂ (fun u' =>
    (∑ j ∈ Finset.range J, h ^ (j + 1) *
      (formalEuler S (fun Y' => formalTransform S j Y' u') X -
        (j : ℂ) * formalTransform S j X u')) +
      (formalDiagonal S X + h * formalSlopeTrunc S J X h) *
        (u' * deriv (fun u'' => formalTransformPartial S J X u'' h) u') -
      formalDiagonal S X * formalTransformPartial S J X u' h -
      h * formalField S X (formalTransformPartial S J X u' h)) u
  have hEulerSubtract : AnalyticAt ℂ (fun u' => ∑ j ∈ Finset.range J,
      h ^ (j + 1) *
        (formalEuler S (fun Y' => formalTransform S j Y' u') X -
          (j : ℂ) * formalTransform S j X u')) u := by
    have hsum : AnalyticAt ℂ
        (∑ j ∈ Finset.range J, fun u' => h ^ (j + 1) *
          (formalEuler S (fun Y' => formalTransform S j Y' u') X -
            (j : ℂ) * formalTransform S j X u')) u := by
      apply Finset.analyticAt_sum (Finset.range J)
      intro j hj
      exact (analyticAt_const (v := h ^ (j + 1))).mul
        ((hEuler j u hu).sub ((analyticAt_const (v := (j : ℂ))).mul (hT j u hu)))
    apply hsum.congr
    filter_upwards [] with u'
    simp
  exact (((hEulerSubtract.add (hL.mul hI)).sub hD).sub hF)

private theorem formalTransformResidual_analyticOn_h (S : AdditiveASpec)
    {ρ₀ η₀ r₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρS : ρ₀ ≤ S.profileRadius)
    (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀) (hηS : η₀ ≤ S.parameterRadius)
    (hr₀ : 0 < r₀) (hr₀S : r₀ ≤ S.stateRadius / 8) {K c : ℝ}
    (hK : 0 < K) (hc : 0 < c)
    (hcoeff : ∀ j : ℕ, ∀ X ∈ formalRoom S (ρ₀ / 4) η₀, ∀ v : ℂ, ‖v‖ < r₀ / 2 →
      ‖formalTransform S j X v‖ ≤ K ^ (j + 1) * (j.factorial : ℝ))
    (hgeom : 3 * K * c ≤ 1 / 2) (hstate : 6 * K ^ 2 * c ≤ S.stateRadius / 4)
    (J : ℕ) (hJ : 1 ≤ J) {X : FormalPoint S} (hX : X ∈ formalRoom S (ρ₀ / 8) η₀)
    (u : ℂ) (hu : ‖u‖ ≤ r₀ / 4) :
    AnalyticOnNhd ℂ (fun h => formalTransformResidual S J X u h) (ball 0 (3 * c / J)) := by
  let V : Set ℂ := ball 0 (3 * c / J)
  have hX0 : X ∈ formalRoom S ρ₀ η₀ := formalRoom_mono S (by linarith) hX
  have hX4 : X ∈ formalRoom S (ρ₀ / 4) η₀ := formalRoom_mono S (by linarith) hX
  have huBall : u ∈ ball (0 : ℂ) (r₀ / 2) := by
    rw [mem_ball_zero_iff]
    linarith [hr₀]
  have hdiffT : ∀ j ∈ Finset.range J, DifferentiableAt ℂ (formalTransform S j X) u := by
    intro j hj
    have hdiff := formalTransform_differentiableOn_fiber S hρ₀ hρS hρ1 hη₀ hηS
      hr₀ hr₀S j hX4
    exact (hdiff u huBall).differentiableAt (isOpen_ball.mem_nhds huBall)
  have hPart : AnalyticOnNhd ℂ (fun h => formalTransformPartial S J X u h) V := by
    change AnalyticOnNhd ℂ (fun h =>
      ∑ j ∈ Finset.range J, formalTransform S j X u * h ^ j) V
    apply Finset.analyticOnNhd_fun_sum (Finset.range J)
    intro j hj
    exact (analyticOnNhd_const (v := formalTransform S j X u)).mul
      (analyticOnNhd_id.pow j)
  have hDerivEq : (fun z => deriv (fun u' => formalTransformPartial S J X u' z) u) =
      (fun z => ∑ j ∈ Finset.range J, deriv (formalTransform S j X) u * z ^ j) := by
    funext z
    exact deriv_formalTransformPartial S J X u z hdiffT
  have hPartialDeriv :
      AnalyticOnNhd ℂ (fun h => deriv (fun u' => formalTransformPartial S J X u' h) u) V := by
    rw [hDerivEq]
    apply Finset.analyticOnNhd_fun_sum (Finset.range J)
    intro j hj
    exact (analyticOnNhd_const (v := deriv (formalTransform S j X) u)).mul
      (analyticOnNhd_id.pow j)
  have hSlope : AnalyticOnNhd ℂ (fun h => formalSlopeTrunc S J X h) V := by
    change AnalyticOnNhd ℂ (fun h =>
      ∑ i ∈ Finset.range J, formalSlope S i X * h ^ i) V
    apply Finset.analyticOnNhd_fun_sum (Finset.range J)
    intro i hi
    exact (analyticOnNhd_const (v := formalSlope S i X)).mul (analyticOnNhd_id.pow i)
  have hEuler : AnalyticOnNhd ℂ
      (fun h => ∑ j ∈ Finset.range J, h ^ (j + 1) *
        (formalEuler S (fun Y' => formalTransform S j Y' u) X -
          (j : ℂ) * formalTransform S j X u)) V := by
    apply Finset.analyticOnNhd_fun_sum (Finset.range J)
    intro j hj
    exact (analyticOnNhd_id.pow (j + 1)).mul (analyticOnNhd_const)
  have hLinear : AnalyticOnNhd ℂ
      (fun h => formalDiagonal S X + h * formalSlopeTrunc S J X h) V :=
    analyticOnNhd_const.add (analyticOnNhd_id.mul hSlope)
  have hInner : AnalyticOnNhd ℂ
      (fun h => u * deriv (fun u' => formalTransformPartial S J X u' h) u) V :=
    (analyticOnNhd_const (v := u)).mul hPartialDeriv
  have hDiagPartial : AnalyticOnNhd ℂ
      (fun h => formalDiagonal S X * formalTransformPartial S J X u h) V :=
    (analyticOnNhd_const (v := formalDiagonal S X)).mul hPart
  have hField : AnalyticOnNhd ℂ (formalField S X) (ball 0 S.stateRadius) :=
    formalField_analyticOn_state S hρS hηS hX0
  have hFieldPartial : AnalyticOnNhd ℂ
      (fun h => formalField S X (formalTransformPartial S J X u h)) V := by
    intro h hh
    have hh' : ‖h‖ ≤ 3 * c / J := by
      have hh0 : ‖h‖ < 3 * c / J := by simpa [V, mem_ball_zero_iff] using hh
      exact hh0.le
    have hu' : ‖u‖ < r₀ / 2 := by nlinarith [hu, hr₀]
    have hstateP := formalTransformPartial_outer_state_bound S hρ₀ hρS hρ1 hη₀ hηS
      hr₀ hr₀S hK hc hcoeff hgeom hstate J hJ hX hu' hh'
    have hPAt := hPart h hh
    have hFAt := hField (formalTransformPartial S J X u h)
      (by simpa [mem_ball_zero_iff] using hstateP)
    exact hFAt.comp hPAt
  have hFieldTerm : AnalyticOnNhd ℂ
      (fun h => h * formalField S X (formalTransformPartial S J X u h)) V :=
    analyticOnNhd_id.mul hFieldPartial
  intro h hh
  have hE := hEuler h hh
  have hL := hLinear h hh
  have hI := hInner h hh
  have hD := hDiagPartial h hh
  have hF := hFieldTerm h hh
  change AnalyticAt ℂ (fun h' =>
    (∑ j ∈ Finset.range J, h' ^ (j + 1) *
      (formalEuler S (fun Y' => formalTransform S j Y' u) X -
        (j : ℂ) * formalTransform S j X u)) +
      (formalDiagonal S X + h' * formalSlopeTrunc S J X h') *
        (u * deriv (fun u' => formalTransformPartial S J X u' h') u) -
      formalDiagonal S X * formalTransformPartial S J X u h' -
      h' * formalField S X (formalTransformPartial S J X u h')) h
  exact (((hE.add (hL.mul hI)).sub hD).sub hF)

/- Proof sketch. From `formal_transform_gevrey` (`‖T̂_j‖ ≤ K^(j+1) j!` on
`formalRoom S (ρ₀/4) η₀ × {‖u‖ < r₀/2}`), `formal_graph_gevrey`, `formal_slope_gevrey`,
Cauchy estimates (`formal_euler_cauchy` from `ρ₀/4` to `ρ₀/8`, `norm_deriv_le_of_ball` from
`r₀/2` to `r₀/4`; joint analyticity from `formal_transform_analytic`) and `j! ≤ J ^ j` for
`j < J`, all the series in `formalTransformResidual` are geometric with ratio `≤ 1/2` for
`‖h‖ ≤ 2 c / J`, `c` small; so the residual is bounded by a constant `M₀` for `‖u‖ < r₀/2`,
`‖h‖ ≤ 2c/J` (the state `P^T` stays in `‖·‖ < stateRadius / 2`).
- Residual difference: for fixed `h` it vanishes at `u = 0` and is bounded by `2 M₀`, so it is at
  most `2 M₀ ‖u‖ / (r₀/2)` (Schwarz, order one); for fixed `u` it vanishes to order `J` in `h`
  (`formal_transform_residual_order`, both at `u` and at `0`), so by
  `norm_le_of_iteratedDeriv_zero` (radii `c/J < 2c/J`) it is at most
  `(4 M₀ ‖u‖ / r₀) (J ‖h‖ / c) ^ J`.
- Partial: `P^T (u) - P^T (0) - u = ∑_{1 ≤ j < J} h ^ j (T̂_j Y u - T̂_j Y 0)` and each term
  vanishes to order two in `u` (`formal_transform_at_zero`: `∂_u T̂_j Y 0 = 0` for `j ≥ 1`), so
  is at most `K^(j+1) j! 2 (‖u‖ / (r₀/2)) ^ 2`; sum geometric.
- Derivative: `∂_u P^T = 1 + ∑_{1 ≤ j < J} h ^ j ∂_u T̂_j`, the sum at most `1`. -/
set_option maxHeartbeats 4000000
/-- On an eighth of the formal room and a quarter of the fiber disk, for
`‖h‖ ≤ c / J`: the residual of the fiber truncation differs from the graph
residual by at most `M ‖u‖ (J ‖h‖ / c) ^ J`, the fiber truncation is
`P^T (0) + u` up to `M ‖u‖ ^ 2`, and its fiber derivative is at most `2`. -/
theorem formal_transform_residual_bound (S : AdditiveASpec) {ρ₀ η₀ r₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) (hr₀ : 0 < r₀) (hr₀S : r₀ ≤ S.stateRadius / 8) :
    ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ J : ℕ, 1 ≤ J → ∀ X ∈ formalRoom S (ρ₀ / 8) η₀,
      ∀ u : ℂ, ‖u‖ ≤ r₀ / 4 → ∀ h : ℂ, ‖h‖ ≤ c / J →
        ‖formalTransformResidual S J X u h - formalTransformResidual S J X 0 h‖ ≤
          M * ‖u‖ * (J * ‖h‖ / c) ^ J ∧
        ‖formalTransformPartial S J X u h - formalTransformPartial S J X 0 h - u‖ ≤
          M * ‖u‖ ^ 2 ∧
        ‖deriv (fun u' => formalTransformPartial S J X u' h) u‖ ≤ 2 := by
  obtain ⟨K, hK, hcoeff⟩ :=
    formal_transform_gevrey S hρ₀ hρS hρ1 hη₀ hηS hr₀ hr₀S
  obtain ⟨Ks, hKs, hslope⟩ := formal_slope_gevrey S hρ₀ hρS hρ1 hη₀ hηS
  let D : ℝ := 2 + 8 * K + 4 * Ks + 64 * K ^ 2 / r₀ ^ 2 +
    24 * K ^ 2 / S.stateRadius + 16 * K ^ 2 / r₀
  have hDpos : 0 < D := by dsimp [D]; positivity [hr₀, S.stateRadius_positive]
  have hD1 : 1 ≤ D := by
    have hrest : 0 ≤ 8 * K + 4 * Ks + 64 * K ^ 2 / r₀ ^ 2 +
        24 * K ^ 2 / S.stateRadius + 16 * K ^ 2 / r₀ :=
      by positivity [hr₀, S.stateRadius_positive, hK, hKs]
    dsimp [D]
    linarith
  have hD8K : 8 * K ≤ D := by
    have hrest : 0 ≤ 2 + 4 * Ks + 64 * K ^ 2 / r₀ ^ 2 +
        24 * K ^ 2 / S.stateRadius + 16 * K ^ 2 / r₀ :=
      by positivity [hr₀, S.stateRadius_positive, hK, hKs]
    dsimp [D]
    linarith
  have hD4Ks : 4 * Ks ≤ D := by
    have hrest : 0 ≤ 2 + 8 * K + 64 * K ^ 2 / r₀ ^ 2 +
        24 * K ^ 2 / S.stateRadius + 16 * K ^ 2 / r₀ :=
      by positivity [hr₀, S.stateRadius_positive, hK, hKs]
    dsimp [D]
    linarith
  have hDQ : 64 * K ^ 2 / r₀ ^ 2 ≤ D := by
    have hrest : 0 ≤ 2 + 8 * K + 4 * Ks +
        24 * K ^ 2 / S.stateRadius + 16 * K ^ 2 / r₀ :=
      by positivity [hr₀, S.stateRadius_positive, hK, hKs]
    dsimp [D]
    linarith
  have hDstate : 24 * K ^ 2 / S.stateRadius ≤ D := by
    have hrest : 0 ≤ 2 + 8 * K + 4 * Ks + 64 * K ^ 2 / r₀ ^ 2 + 16 * K ^ 2 / r₀ :=
      by positivity [hr₀, S.stateRadius_positive, hK, hKs]
    dsimp [D]
    linarith
  have hDderiv : 16 * K ^ 2 / r₀ ≤ D := by
    have hrest : 0 ≤ 2 + 8 * K + 4 * Ks + 64 * K ^ 2 / r₀ ^ 2 +
        24 * K ^ 2 / S.stateRadius := by positivity [S.stateRadius_positive, hK, hKs]
    dsimp [D]
    linarith
  let c : ℝ := 1 / D
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by
    have hrecip := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hD1
    simpa [c] using hrecip
  have hc8K : c ≤ 1 / (8 * K) := by
    dsimp [c]
    exact one_div_le_one_div_of_le (by positivity) hD8K
  have hc4Ks : c ≤ 1 / (4 * Ks) := by
    dsimp [c]
    exact one_div_le_one_div_of_le (by positivity) hD4Ks
  have hcQ : c ≤ r₀ ^ 2 / (64 * K ^ 2) := by
    dsimp [c]
    calc
      1 / D ≤ 1 / (64 * K ^ 2 / r₀ ^ 2) :=
        one_div_le_one_div_of_le (by positivity) hDQ
      _ = r₀ ^ 2 / (64 * K ^ 2) := by field_simp [ne_of_gt hr₀, ne_of_gt hK]
  have hcState : c ≤ S.stateRadius / (24 * K ^ 2) := by
    dsimp [c]
    calc
      1 / D ≤ 1 / (24 * K ^ 2 / S.stateRadius) :=
        one_div_le_one_div_of_le (by positivity [S.stateRadius_positive, hK]) hDstate
      _ = S.stateRadius / (24 * K ^ 2) := by
        field_simp [ne_of_gt S.stateRadius_positive, ne_of_gt hK]
  have hcDeriv : c ≤ r₀ / (16 * K ^ 2) := by
    dsimp [c]
    calc
      1 / D ≤ 1 / (16 * K ^ 2 / r₀) :=
        one_div_le_one_div_of_le (by positivity) hDderiv
      _ = r₀ / (16 * K ^ 2) := by field_simp [ne_of_gt hr₀, ne_of_gt hK]
  have h8c : 8 * K * c ≤ 1 := by
    calc
      8 * K * c ≤ 8 * K * (1 / (8 * K)) :=
        mul_le_mul_of_nonneg_left hc8K (by positivity)
      _ = 1 := by field_simp [ne_of_gt hK]
  have h4Ksc : 4 * Ks * c ≤ 1 := by
    calc
      4 * Ks * c ≤ 4 * Ks * (1 / (4 * Ks)) :=
        mul_le_mul_of_nonneg_left hc4Ks (by positivity)
      _ = 1 := by field_simp [ne_of_gt hKs]
  have hgeom : 4 * K * c ≤ 1 / 2 := by nlinarith [h8c]
  have hgeom3 : 3 * K * c ≤ 1 / 2 := by nlinarith [hgeom]
  have hgeomS : 2 * Ks * c ≤ 1 / 2 := by nlinarith [h4Ksc]
  have hsmallQ2 : 64 * K ^ 2 * c / r₀ ^ 2 ≤ 1 := by
    calc
      64 * K ^ 2 * c / r₀ ^ 2 = (64 * K ^ 2 / r₀ ^ 2) * c := by ring
      _ ≤ (64 * K ^ 2 / r₀ ^ 2) * (r₀ ^ 2 / (64 * K ^ 2)) :=
        mul_le_mul_of_nonneg_left hcQ (by positivity)
      _ = 1 := by field_simp [ne_of_gt hr₀, ne_of_gt hK]
  have hstate : 6 * K ^ 2 * c ≤ S.stateRadius / 4 := by
    calc
      6 * K ^ 2 * c ≤ 6 * K ^ 2 * (S.stateRadius / (24 * K ^ 2)) :=
        mul_le_mul_of_nonneg_left hcState (by positivity)
      _ = S.stateRadius / 4 := by field_simp [ne_of_gt hK]; ring
  have hderivSmall : 16 * K ^ 2 * c / r₀ ≤ 1 := by
    calc
      16 * K ^ 2 * c / r₀ = (16 * K ^ 2 / r₀) * c := by ring
      _ ≤ (16 * K ^ 2 / r₀) * (r₀ / (16 * K ^ 2)) :=
        mul_le_mul_of_nonneg_left hcDeriv (by positivity)
      _ = 1 := by field_simp [ne_of_gt hr₀, ne_of_gt hK]
  let M₀ : ℝ := 1 + 8 * profileWeightSum S.slow * K + 4 * K + r₀ +
    2 * Ks * r₀ + r₀ / 2 + 12 * K ^ 2 + S.stateRadius / 2 + 2 * S.field.bound
  have hW : 0 ≤ profileWeightSum S.slow := by
    dsimp [profileWeightSum]
    positivity
  have hM₀ : 0 < M₀ := by
    have hterm1 : 0 ≤ 8 * profileWeightSum S.slow * K :=
      mul_nonneg (mul_nonneg (by norm_num) hW) hK.le
    have hterm2 : 0 ≤ 2 * Ks * r₀ := by positivity
    have hterm3 : 0 ≤ 12 * K ^ 2 := by positivity
    have hterm4 : 0 ≤ 2 * S.field.bound := by
      exact mul_nonneg (by norm_num) S.field.bound_positive.le
    dsimp [M₀]
    nlinarith [hterm1, hterm2, hterm3, hterm4, hK.le, hKs.le, hr₀.le,
      S.stateRadius_positive.le]
  let L : ℝ := 16 * M₀ / r₀
  have hL : 0 < L := by dsimp [L]; positivity
  let M : ℝ := 1 + L
  have hM : 0 < M := by dsimp [M]; positivity
  have hML : L ≤ M := by dsimp [M]; linarith
  refine ⟨M, c, hM, hc, ?_⟩
  intro J hJ X hX u hu h hsmall
  have hJpos : (0 : ℝ) < J := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have h2cJ : c / J ≤ 2 * c / J := by
    apply div_le_div_of_nonneg_right
    · nlinarith [hc]
    · exact hJpos.le
  have hh2 : ‖h‖ ≤ 2 * c / J := hsmall.trans h2cJ
  have hM0bound (v z : ℂ) (hv : ‖v‖ ≤ r₀ / 4) (hz : ‖z‖ ≤ 2 * c / J) :
      ‖formalTransformResidual S J X v z‖ ≤ M₀ := by
    have hres := formalTransformResidual_uniform_bound S hρ₀ hρS hρ1 hη₀ hηS
      hr₀ hr₀S (K := K) (Ks := Ks) (c := c) hK hKs hc hc1 hcoeff hslope
      hgeom hgeomS hsmallQ2 hstate hderivSmall J hJ hX hv hz
    simpa [M₀] using hres.1
  have hzeroFiber : ‖(0 : ℂ)‖ ≤ r₀ / 4 := by
    have hnonneg : (0 : ℝ) ≤ r₀ / 4 := by positivity
    simpa using hnonneg
  have hFiberLip : ∀ z : ℂ, ‖z‖ ≤ 2 * c / J →
      ‖formalTransformResidual S J X u z - formalTransformResidual S J X 0 z‖ ≤
        L * ‖u‖ := by
    intro z hz
    let Fz : ℂ → ℂ := fun v =>
      formalTransformResidual S J X v z - formalTransformResidual S J X 0 z
    have hResAnalytic := formalTransformResidual_analyticOn_u S hρ₀ hρS hρ1 hη₀ hηS
      hr₀ hr₀S (K := K) (c := c) hK hc hcoeff hgeom3 hstate J hJ hX z hz
    have hFAnalytic : AnalyticOnNhd ℂ Fz (ball 0 (r₀ / 2)) := by
      dsimp [Fz]
      exact hResAnalytic.sub (analyticOnNhd_const (v := formalTransformResidual S J X 0 z))
    have hFDiff : DifferentiableOn ℂ Fz (ball 0 (r₀ / 2)) := hFAnalytic.differentiableOn
    have hFbound : ∀ v ∈ closedBall (0 : ℂ) (r₀ / 4), ‖Fz v‖ ≤ 2 * M₀ := by
      intro v hv
      have hvnorm : ‖v‖ ≤ r₀ / 4 := by simpa [mem_closedBall_zero_iff] using hv
      have hfirst := hM0bound v z hvnorm hz
      have hsecond := hM0bound 0 z hzeroFiber hz
      dsimp [Fz]
      calc
        ‖formalTransformResidual S J X v z - formalTransformResidual S J X 0 z‖ ≤
            ‖formalTransformResidual S J X v z‖ +
              ‖formalTransformResidual S J X 0 z‖ := norm_sub_le _ _
        _ ≤ M₀ + M₀ := add_le_add hfirst hsecond
        _ = 2 * M₀ := by ring
    have hFvanish : ∀ k < 1, iteratedDeriv k Fz 0 = 0 := by
      intro k hk
      have hk0 : k = 0 := by omega
      subst k
      simp [Fz]
    have hρpos : 0 < r₀ / 4 := by positivity
    have hρρ' : r₀ / 4 < r₀ / 2 := by linarith [hr₀]
    by_cases huHalf : ‖u‖ ≤ r₀ / 8
    · have huHalf' : ‖u‖ ≤ (r₀ / 4) / 2 := by
        calc
          ‖u‖ ≤ r₀ / 8 := huHalf
          _ = (r₀ / 4) / 2 := by ring
      have hSch := norm_le_of_iteratedDeriv_zero_local (f := Fz) (ρ := r₀ / 4)
        (ρ' := r₀ / 2) (M := 2 * M₀) hρpos hρρ' hFDiff hFbound hFvanish huHalf'
      calc
        ‖formalTransformResidual S J X u z - formalTransformResidual S J X 0 z‖ ≤
            2 * (2 * M₀) * (‖u‖ / (r₀ / 4)) ^ 1 := by
          simpa [Fz] using hSch
        _ = L * ‖u‖ := by dsimp [L]; field_simp [ne_of_gt hr₀]; ring
    · have huClosed : u ∈ closedBall (0 : ℂ) (r₀ / 4) := by
        rw [mem_closedBall_zero_iff]
        exact hu
      have huLarge : r₀ / 8 < ‖u‖ := lt_of_not_ge huHalf
      have hbound := hFbound u huClosed
      calc
        ‖formalTransformResidual S J X u z - formalTransformResidual S J X 0 z‖ ≤ 2 * M₀ := hbound
        _ = L * (r₀ / 8) := by dsimp [L]; field_simp [ne_of_gt hr₀]; ring
        _ ≤ L * ‖u‖ := mul_le_mul_of_nonneg_left huLarge.le hL.le
  let G : ℂ → ℂ := fun z =>
    formalTransformResidual S J X u z - formalTransformResidual S J X 0 z
  have hResUh := formalTransformResidual_analyticOn_h S hρ₀ hρS hρ1 hη₀ hηS
    hr₀ hr₀S (K := K) (c := c) hK hc hcoeff hgeom3 hstate J hJ hX u hu
  have hRes0h := formalTransformResidual_analyticOn_h S hρ₀ hρS hρ1 hη₀ hηS
    hr₀ hr₀S (K := K) (c := c) hK hc hcoeff hgeom3 hstate J hJ hX 0 hzeroFiber
  have hGAnalytic : AnalyticOnNhd ℂ G (ball 0 (3 * c / J)) := by
    dsimp [G]
    exact hResUh.sub hRes0h
  have hGDiff : DifferentiableOn ℂ G (ball 0 (3 * c / J)) := hGAnalytic.differentiableOn
  have hGbound : ∀ z ∈ closedBall (0 : ℂ) (2 * c / J), ‖G z‖ ≤ L * ‖u‖ := by
    intro z hz
    have hz' : ‖z‖ ≤ 2 * c / J := by simpa [mem_closedBall_zero_iff] using hz
    simpa [G] using hFiberLip z hz'
  have hX0 : X ∈ formalRoom S ρ₀ η₀ := formalRoom_mono S (by linarith) hX
  have hOrders := formal_transform_residual_order S hρ₀ hρS hρ1 hη₀ hηS J hX0
  have huState : ‖u‖ < S.stateRadius / 4 := by
    calc
      ‖u‖ ≤ r₀ / 4 := hu
      _ ≤ S.stateRadius / 32 := by nlinarith [hr₀S]
      _ < S.stateRadius / 4 := by nlinarith [S.stateRadius_positive]
  have hzeroState : ‖(0 : ℂ)‖ < S.stateRadius / 4 := by
    simpa using (div_pos S.stateRadius_positive (by norm_num : (0 : ℝ) < 4))
  have hOrdU := hOrders.1 u huState
  have hOrd0 := hOrders.1 0 hzeroState
  have hGvanish : ∀ k < J, iteratedDeriv k G 0 = 0 := by
    intro k hk
    have h3cJ : 0 < 3 * c / J := div_pos (by positivity) hJpos
    have hzeroH : (0 : ℂ) ∈ ball 0 (3 * c / J) := by
      rw [mem_ball_zero_iff]
      simpa using h3cJ
    have hUAt := hResUh 0 hzeroH
    have h0At := hRes0h 0 hzeroH
    have hUcont : ContDiffAt ℂ k (fun z => formalTransformResidual S J X u z) 0 :=
      hUAt.contDiffAt
    have h0cont : ContDiffAt ℂ k (fun z => formalTransformResidual S J X 0 z) 0 :=
      h0At.contDiffAt
    have hfun : (fun z => formalTransformResidual S J X u z -
        formalTransformResidual S J X 0 z) =
        (fun z => formalTransformResidual S J X u z) -
          (fun z => formalTransformResidual S J X 0 z) := rfl
    change iteratedDeriv k
      (fun z => formalTransformResidual S J X u z - formalTransformResidual S J X 0 z) 0 = 0
    rw [hfun, iteratedDeriv_sub hUcont h0cont, hOrdU k hk, hOrd0 k hk]
    simp
  have hρh : 0 < 2 * c / J := by positivity
  have hρhρ' : 2 * c / J < 3 * c / J := by
    exact (div_lt_div_iff_of_pos_right hJpos).2 (by nlinarith [hc])
  have hhalf : ‖h‖ ≤ (2 * c / J) / 2 := by
    calc
      ‖h‖ ≤ c / J := hsmall
      _ = (2 * c / J) / 2 := by ring
  have hSchJ := norm_le_of_iteratedDeriv_zero_local (f := G) (ρ := 2 * c / J)
    (ρ' := 3 * c / J) (M := L * ‖u‖) hρh hρhρ' hGDiff hGbound hGvanish hhalf
  let x : ℝ := J * ‖h‖ / c
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hratio : ‖h‖ / (2 * c / J) = x * (1 / 2 : ℝ) := by
    dsimp [x]
    field_simp [ne_of_gt hJpos, ne_of_gt hc]
  have hscale : 2 * (1 / 2 : ℝ) ^ J ≤ 1 := by
    have hpow : ∀ n : ℕ, 1 ≤ n → (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
      intro n hn
      cases n with
      | zero => omega
      | succ n =>
        rw [pow_succ]
        calc
          (1 / 2 : ℝ) ^ n * (1 / 2) ≤ 1 * (1 / 2) :=
            mul_le_mul_of_nonneg_right
              (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
          _ = 1 / 2 := by ring
    calc
      2 * (1 / 2 : ℝ) ^ J ≤ 2 * (1 / 2) :=
        mul_le_mul_of_nonneg_left (hpow J hJ) (by norm_num)
      _ = 1 := by norm_num
  have hresidual :
      ‖formalTransformResidual S J X u h - formalTransformResidual S J X 0 h‖ ≤
        M * ‖u‖ * (J * ‖h‖ / c) ^ J := by
    have hcoefnon : 0 ≤ L * ‖u‖ * x ^ J := by positivity
    calc
      _ = ‖G h‖ := by rfl
      _ ≤ 2 * (L * ‖u‖) * (‖h‖ / (2 * c / J)) ^ J := hSchJ
      _ = (L * ‖u‖ * x ^ J) * (2 * (1 / 2 : ℝ) ^ J) := by
        rw [hratio, mul_pow]
        ring_nf
      _ ≤ (L * ‖u‖ * x ^ J) * 1 :=
        mul_le_mul_of_nonneg_left hscale hcoefnon
      _ = L * ‖u‖ * x ^ J := by ring
      _ ≤ M * ‖u‖ * x ^ J := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hML (norm_nonneg u)) (pow_nonneg hx0 J)
      _ = M * ‖u‖ * (J * ‖h‖ / c) ^ J := by dsimp [x]
  have hgeom' : 2 * K * (2 * c) ≤ 1 / 2 := by nlinarith [hgeom]
  have hsmallQ' : 32 * K ^ 2 * (2 * c) / r₀ ^ 2 ≤ 1 := by
    calc
      32 * K ^ 2 * (2 * c) / r₀ ^ 2 = 64 * K ^ 2 * c / r₀ ^ 2 := by ring
      _ ≤ 1 := hsmallQ2
  have hderivSmall' : 8 * K ^ 2 * (2 * c) / r₀ ≤ 1 := by
    calc
      8 * K ^ 2 * (2 * c) / r₀ = 16 * K ^ 2 * c / r₀ := by ring
      _ ≤ 1 := hderivSmall
  have hpartialControl := formalTransformPartial_small_bounds S hρ₀ hρS hρ1 hη₀ hηS
    hr₀ hr₀S (K := K) (c := 2 * c) hK (by positivity) hcoeff hgeom' hsmallQ'
    hderivSmall' J hJ hX hu hh2
  refine ⟨hresidual, ?_, hpartialControl.2⟩
  calc
    ‖formalTransformPartial S J X u h - formalTransformPartial S J X 0 h - u‖ ≤
        ‖u‖ ^ 2 := hpartialControl.1
    _ ≤ M * ‖u‖ ^ 2 := by nlinarith [hM, sq_nonneg ‖u‖]

end Hilbert16.AdditiveA
