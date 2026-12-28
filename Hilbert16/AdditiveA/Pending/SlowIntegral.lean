import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
/-! # Integrals of slow profiles along an action segment -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set

/-- The constant of the slow integral of one nonzero exponent. -/
def slowIntegralConstant (e : ℝ) : ℝ :=
  if e < 0 then (5 : ℝ) ^ (1 - e) / (-e) else max ((2 : ℝ) ^ (e - 1)) ((5 : ℝ) ^ (1 - e)) * 2 ^ e / e

private lemma hasDerivAt_linear_rpow (a b : ℝ) (e : ℝ) (τ : ℝ) (hN : 0 < a + τ * b) :
    HasDerivAt (fun t => (a + t * b) ^ e) (e * (a + τ * b) ^ (e - 1) * b) τ := by
  have h1 : HasDerivAt (fun t => a + t * b) b τ := by
    have h_id := hasDerivAt_id τ
    have h_mul := h_id.mul_const b
    have h_add := h_mul.const_add a
    simpa using h_add
  have h2 : HasDerivAt (fun x => x ^ e) (e * (a + τ * b) ^ (e - 1)) (a + τ * b) :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hN))
  exact h2.comp τ h1

private lemma div_rpow_div_self (a x : ℝ) (ha : 0 ≤ a) (hx : 0 < x) (e : ℝ) :
    (a / x) ^ (-e) / x = a ^ (-e) * x ^ (e - 1) := by
  rw [Real.div_rpow ha hx.le (-e)]
  have hx_sub : x ^ (e - 1) = x ^ e / x := Real.rpow_sub_one (ne_of_gt hx) e
  rw [hx_sub]
  have hx_neg : (x ^ (-e))⁻¹ = x ^ e := by
    rw [← Real.rpow_neg hx.le (-e), neg_neg]
  have h_div : a ^ (-e) / x ^ (-e) = a ^ (-e) * (x ^ (-e))⁻¹ := div_eq_mul_inv _ _
  rw [h_div, hx_neg]
  ring

private lemma rpow_div_self (x B : ℝ) (hx : 0 < x) (hB : 0 ≤ B) (e : ℝ) :
    (x / B) ^ e / x = x ^ (e - 1) / B ^ e := by
  rw [Real.div_rpow hx.le hB e]
  have hx_sub : x ^ (e - 1) = x ^ e / x := Real.rpow_sub_one (ne_of_gt hx) e
  rw [hx_sub]
  ring

private lemma norm_sub_le_of_hasDerivAt_boundary
    {φ h : ℝ → ℂ} (hφ : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt φ (h τ) τ)
    {K K' : ℝ → ℝ} (hKcont : ContinuousOn K (Icc (0 : ℝ) 1))
    (hKderiv : ∀ τ ∈ Ico (0 : ℝ) 1, HasDerivAt K (K' τ) τ)
    (hK0 : 0 ≤ K 0)
    (hbound : ∀ τ ∈ Ico (0 : ℝ) 1, ‖h τ‖ ≤ K' τ) :
    ‖φ 1 - φ 0‖ ≤ K 1 := by
  let f := fun τ => φ τ - φ 0
  have hf_cont : ContinuousOn f (Icc 0 1) := by
    have hφ_cont : ContinuousOn φ (Icc 0 1) :=
      fun τ hτ => (hφ τ hτ).continuousAt.continuousWithinAt
    exact hφ_cont.sub continuousOn_const
  have hf_deriv : ∀ τ ∈ Ico (0 : ℝ) 1, HasDerivWithinAt f (h τ) (Ici τ) τ := by
    intro τ hτ
    have hτ_icc : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.le⟩
    exact ((hφ τ hτ_icc).sub_const (φ 0)).hasDerivWithinAt
  have hK_deriv : ∀ τ ∈ Ico (0 : ℝ) 1, HasDerivWithinAt K (K' τ) (Ici τ) τ := by
    intro τ hτ
    exact (hKderiv τ hτ).hasDerivWithinAt
  have hf0 : ‖f 0‖ ≤ K 0 := by
    change ‖φ 0 - φ 0‖ ≤ K 0
    rw [sub_self, norm_zero]
    exact hK0
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    hf_cont hf_deriv hf0 hKcont hK_deriv hbound h1_mem
  exact hle

private lemma slow_integral_le_of_neg {a b B : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {e : ℝ}
    (he : e < 0) {g : ℝ → ℝ} (hg : ∀ τ ∈ Icc (0 : ℝ) 1, (a + τ * b) / 5 ≤ g τ ∧ g τ ≤ 2 * (a + τ * b))
    {φ h : ℝ → ℂ} (hφ : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt φ (h τ) τ) {M : ℝ} (hM : 0 ≤ M)
    (hh : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖h τ‖ ≤ M * (if e < 0 then (a / g τ) ^ (-e) else (g τ / B) ^ e) * b / g τ) :
    ‖φ 1 - φ 0‖ ≤ M * slowIntegralConstant e := by
  let C : ℝ := M * (5 : ℝ) ^ (1 - e) * a ^ (-e) / (-e)
  let K : ℝ → ℝ := fun τ => C * (a ^ e - (a + τ * b) ^ e)
  let K' : ℝ → ℝ := fun τ => M * (5 : ℝ) ^ (1 - e) * a ^ (-e) * (a + τ * b) ^ (e - 1) * b
  have hKderiv_all : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt K (K' τ) τ := by
    intro τ hτ
    have hN : 0 < a + τ * b := by linarith [mul_nonneg hτ.1 hb]
    have h1 := hasDerivAt_linear_rpow a b e τ hN
    have h2 := (hasDerivAt_const τ (a ^ e)).sub h1
    have h_sub : (0 : ℝ) - e * (a + τ * b) ^ (e - 1) * b =
        (-e) * ((a + τ * b) ^ (e - 1) * b) := by ring
    rw [h_sub] at h2
    have h3 := h2.const_mul C
    have hne : -e ≠ 0 := ne_of_gt (neg_pos.mpr he)
    have h_alg : C * ((-e) * ((a + τ * b) ^ (e - 1) * b)) = K' τ := by
      dsimp [C, K']
      have : M * (5 : ℝ) ^ (1 - e) * a ^ (-e) / (-e) * ((-e) * ((a + τ * b) ^ (e - 1) * b)) =
          (M * (5 : ℝ) ^ (1 - e) * a ^ (-e) * ((a + τ * b) ^ (e - 1) * b)) * ((-e) / (-e)) := by ring
      rw [this, div_self hne, mul_one]
      ring
    rw [h_alg] at h3
    dsimp [K]
    exact h3
  have hKderiv : ∀ τ ∈ Ico (0 : ℝ) 1, HasDerivAt K (K' τ) τ :=
    fun τ hτ => hKderiv_all τ ⟨hτ.1, hτ.2.le⟩
  have hKcont : ContinuousOn K (Icc 0 1) :=
    fun τ hτ => (hKderiv_all τ hτ).continuousAt.continuousWithinAt
  have hK0 : 0 ≤ K 0 := by
    dsimp [K]
    have : a + (0 : ℝ) * b = a := by ring
    rw [this, sub_self, mul_zero]
  have hbound : ∀ τ ∈ Ico (0 : ℝ) 1, ‖h τ‖ ≤ K' τ := by
    intro τ hτ
    have hτ_icc : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.le⟩
    have hN : 0 < a + τ * b := by linarith [mul_nonneg hτ.1 hb]
    have hgpos : 0 < g τ := by linarith [(hg τ hτ_icc).1]
    have h_h := hh τ hτ_icc
    rw [if_pos he] at h_h
    have h_rew : M * (a / g τ) ^ (-e) * b / g τ = M * a ^ (-e) * (g τ) ^ (e - 1) * b := by
      calc
        M * (a / g τ) ^ (-e) * b / g τ = M * ((a / g τ) ^ (-e) / g τ) * b := by ring
        _ = M * (a ^ (-e) * (g τ) ^ (e - 1)) * b := by
          rw [div_rpow_div_self a (g τ) ha.le hgpos e]
        _ = M * a ^ (-e) * (g τ) ^ (e - 1) * b := by ring
    rw [h_rew] at h_h
    have he1 : e - 1 ≤ 0 := by linarith
    have hg_lower : (a + τ * b) / 5 ≤ g τ := (hg τ hτ_icc).1
    have h5pos : (0 : ℝ) < (a + τ * b) / 5 := by linarith
    have h_rpow_le : (g τ) ^ (e - 1) ≤ ((a + τ * b) / 5) ^ (e - 1) :=
      Real.rpow_le_rpow_of_nonpos h5pos hg_lower he1
    have h_div_5 : ((a + τ * b) / 5) ^ (e - 1) = (5 : ℝ) ^ (1 - e) * (a + τ * b) ^ (e - 1) := by
      rw [Real.div_rpow hN.le (by norm_num) (e - 1)]
      have h5neg : ((5 : ℝ) ^ (e - 1))⁻¹ = (5 : ℝ) ^ (1 - e) := by
        rw [show 1 - e = - (e - 1) by ring, ← Real.rpow_neg (by norm_num) (e - 1)]
      rw [div_eq_mul_inv, h5neg, mul_comm]
    have h_gt_le : (g τ) ^ (e - 1) ≤ (5 : ℝ) ^ (1 - e) * (a + τ * b) ^ (e - 1) :=
      h_rpow_le.trans_eq h_div_5
    have h_M_pos : 0 ≤ M * a ^ (-e) := by
      refine mul_nonneg hM (Real.rpow_nonneg ha.le (-e))
    have h_mul1 : M * a ^ (-e) * (g τ) ^ (e - 1) ≤
        M * a ^ (-e) * ((5 : ℝ) ^ (1 - e) * (a + τ * b) ^ (e - 1)) :=
      mul_le_mul_of_nonneg_left h_gt_le h_M_pos
    have h_mul2 : M * a ^ (-e) * (g τ) ^ (e - 1) * b ≤
        (M * a ^ (-e) * ((5 : ℝ) ^ (1 - e) * (a + τ * b) ^ (e - 1))) * b :=
      mul_le_mul_of_nonneg_right h_mul1 hb
    have h_alg2 : (M * a ^ (-e) * ((5 : ℝ) ^ (1 - e) * (a + τ * b) ^ (e - 1))) * b = K' τ := by
      dsimp [K']
      ring
    rw [h_alg2] at h_mul2
    exact h_h.trans h_mul2
  have h_norm_le : ‖φ 1 - φ 0‖ ≤ K 1 :=
    norm_sub_le_of_hasDerivAt_boundary hφ hKcont hKderiv hK0 hbound
  have hK1_le : K 1 ≤ M * slowIntegralConstant e := by
    dsimp [K, C, slowIntegralConstant]
    rw [if_pos he]
    have hab_pos : 0 < a + (1 : ℝ) * b := by linarith
    have hrpow_pos : 0 < (a + (1 : ℝ) * b) ^ e := Real.rpow_pos_of_pos hab_pos e
    have h_diff_le : a ^ e - (a + (1 : ℝ) * b) ^ e ≤ a ^ e := by linarith
    have hC_pos : 0 ≤ M * (5 : ℝ) ^ (1 - e) * a ^ (-e) / (-e) := by
      refine div_nonneg (mul_nonneg (mul_nonneg hM (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg ha.le _)) (by linarith)
    have h_prod_le : (M * (5 : ℝ) ^ (1 - e) * a ^ (-e) / (-e)) * (a ^ e - (a + (1 : ℝ) * b) ^ e) ≤
        (M * (5 : ℝ) ^ (1 - e) * a ^ (-e) / (-e)) * a ^ e :=
      mul_le_mul_of_nonneg_left h_diff_le hC_pos
    have h_cancel : a ^ (-e) * a ^ e = 1 := by
      rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
    have h_alg3 : (M * (5 : ℝ) ^ (1 - e) * a ^ (-e) / (-e)) * a ^ e =
        M * ((5 : ℝ) ^ (1 - e) / (-e)) := by
      calc
        (M * (5 : ℝ) ^ (1 - e) * a ^ (-e) / (-e)) * a ^ e =
            (M * (5 : ℝ) ^ (1 - e) / (-e)) * (a ^ (-e) * a ^ e) := by ring
        _ = (M * (5 : ℝ) ^ (1 - e) / (-e)) * 1 := by rw [h_cancel]
        _ = M * ((5 : ℝ) ^ (1 - e) / (-e)) := by ring
    rw [h_alg3] at h_prod_le
    exact h_prod_le
  exact h_norm_le.trans hK1_le

private lemma slow_integral_le_of_pos {a b B : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hB : a + b ≤ 2 * B) {e : ℝ}
    (he : 0 < e) {g : ℝ → ℝ} (hg : ∀ τ ∈ Icc (0 : ℝ) 1, (a + τ * b) / 5 ≤ g τ ∧ g τ ≤ 2 * (a + τ * b))
    {φ h : ℝ → ℂ} (hφ : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt φ (h τ) τ) {M : ℝ} (hM : 0 ≤ M)
    (hh : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖h τ‖ ≤ M * (if e < 0 then (a / g τ) ^ (-e) else (g τ / B) ^ e) * b / g τ) :
    ‖φ 1 - φ 0‖ ≤ M * slowIntegralConstant e := by
  let c_pos : ℝ := max ((2 : ℝ) ^ (e - 1)) ((5 : ℝ) ^ (1 - e))
  have hB_pos : 0 < B := by linarith
  have he_ne : e ≠ 0 := he.ne'
  let C : ℝ := M * c_pos / (e * B ^ e)
  let K : ℝ → ℝ := fun τ => C * ((a + τ * b) ^ e - a ^ e)
  let K' : ℝ → ℝ := fun τ => M * c_pos * (a + τ * b) ^ (e - 1) * b / B ^ e
  have hKderiv_all : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt K (K' τ) τ := by
    intro τ hτ
    have hN : 0 < a + τ * b := by linarith [mul_nonneg hτ.1 hb]
    have h1 := hasDerivAt_linear_rpow a b e τ hN
    have h2 := h1.sub_const (a ^ e)
    have h3 := h2.const_mul C
    have h_alg : C * (e * (a + τ * b) ^ (e - 1) * b) = K' τ := by
      dsimp [C, K']
      have : M * c_pos / (e * B ^ e) * (e * (a + τ * b) ^ (e - 1) * b) =
          (M * c_pos * ((a + τ * b) ^ (e - 1) * b) / B ^ e) * (e / e) := by ring
      rw [this, div_self he_ne, mul_one]
      ring
    have h4 : HasDerivAt K (C * (e * (a + τ * b) ^ (e - 1) * b)) τ := h3
    rw [h_alg] at h4
    exact h4
  have hKderiv : ∀ τ ∈ Ico (0 : ℝ) 1, HasDerivAt K (K' τ) τ :=
    fun τ hτ => hKderiv_all τ ⟨hτ.1, hτ.2.le⟩
  have hKcont : ContinuousOn K (Icc 0 1) :=
    fun τ hτ => (hKderiv_all τ hτ).continuousAt.continuousWithinAt
  have hK0 : 0 ≤ K 0 := by
    dsimp [K]
    have : a + (0 : ℝ) * b = a := by ring
    rw [this, sub_self, mul_zero]
  have hbound : ∀ τ ∈ Ico (0 : ℝ) 1, ‖h τ‖ ≤ K' τ := by
    intro τ hτ
    have hτ_icc : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.le⟩
    have hN : 0 < a + τ * b := by linarith [mul_nonneg hτ.1 hb]
    have hgpos : 0 < g τ := by linarith [(hg τ hτ_icc).1]
    have h_h := hh τ hτ_icc
    have he_not_neg : ¬(e < 0) := by linarith
    rw [if_neg he_not_neg] at h_h
    have h_rew : M * (g τ / B) ^ e * b / g τ = M * ((g τ) ^ (e - 1) / B ^ e) * b := by
      calc
        M * (g τ / B) ^ e * b / g τ = M * ((g τ / B) ^ e / g τ) * b := by ring
        _ = M * ((g τ) ^ (e - 1) / B ^ e) * b := by
          rw [rpow_div_self (g τ) B hgpos hB_pos.le e]
    rw [h_rew] at h_h
    have h_rpow_le : (g τ) ^ (e - 1) ≤ c_pos * (a + τ * b) ^ (e - 1) := by
      by_cases he1 : 1 ≤ e
      · have he_sub : 0 ≤ e - 1 := by linarith
        have hg_upper : g τ ≤ 2 * (a + τ * b) := (hg τ hτ_icc).2
        have h1_le := Real.rpow_le_rpow hgpos.le hg_upper he_sub
        have h2_eq : (2 * (a + τ * b)) ^ (e - 1) = (2 : ℝ) ^ (e - 1) * (a + τ * b) ^ (e - 1) :=
          Real.mul_rpow (by norm_num) hN.le
        rw [h2_eq] at h1_le
        have hc : (2 : ℝ) ^ (e - 1) ≤ c_pos := le_max_left _ _
        have hN_nonneg : 0 ≤ (a + τ * b) ^ (e - 1) := Real.rpow_nonneg hN.le (e - 1)
        have h3_le : (2 : ℝ) ^ (e - 1) * (a + τ * b) ^ (e - 1) ≤ c_pos * (a + τ * b) ^ (e - 1) :=
          mul_le_mul_of_nonneg_right hc hN_nonneg
        exact h1_le.trans h3_le
      · have he_sub : e - 1 ≤ 0 := by linarith
        have hg_lower : (a + τ * b) / 5 ≤ g τ := (hg τ hτ_icc).1
        have h5pos : (0 : ℝ) < (a + τ * b) / 5 := by linarith
        have h1_le := Real.rpow_le_rpow_of_nonpos h5pos hg_lower he_sub
        have h_div_5 : ((a + τ * b) / 5) ^ (e - 1) = (5 : ℝ) ^ (1 - e) * (a + τ * b) ^ (e - 1) := by
          rw [Real.div_rpow hN.le (by norm_num) (e - 1)]
          have h5neg : ((5 : ℝ) ^ (e - 1))⁻¹ = (5 : ℝ) ^ (1 - e) := by
            rw [show 1 - e = - (e - 1) by ring, ← Real.rpow_neg (by norm_num) (e - 1)]
          rw [div_eq_mul_inv, h5neg, mul_comm]
        rw [h_div_5] at h1_le
        have hc : (5 : ℝ) ^ (1 - e) ≤ c_pos := le_max_right _ _
        have hN_nonneg : 0 ≤ (a + τ * b) ^ (e - 1) := Real.rpow_nonneg hN.le (e - 1)
        have h3_le : (5 : ℝ) ^ (1 - e) * (a + τ * b) ^ (e - 1) ≤ c_pos * (a + τ * b) ^ (e - 1) :=
          mul_le_mul_of_nonneg_right hc hN_nonneg
        exact h1_le.trans h3_le
    have hBe_pos : 0 < B ^ e := Real.rpow_pos_of_pos hB_pos e
    have h_div_le : (g τ) ^ (e - 1) / B ^ e ≤ (c_pos * (a + τ * b) ^ (e - 1)) / B ^ e :=
      div_le_div_of_nonneg_right h_rpow_le hBe_pos.le
    have h_mul1 : M * ((g τ) ^ (e - 1) / B ^ e) ≤ M * ((c_pos * (a + τ * b) ^ (e - 1)) / B ^ e) :=
      mul_le_mul_of_nonneg_left h_div_le hM
    have h_mul2 : M * ((g τ) ^ (e - 1) / B ^ e) * b ≤
        (M * ((c_pos * (a + τ * b) ^ (e - 1)) / B ^ e)) * b :=
      mul_le_mul_of_nonneg_right h_mul1 hb
    have h_alg2 : (M * ((c_pos * (a + τ * b) ^ (e - 1)) / B ^ e)) * b = K' τ := by
      dsimp [K']
      ring
    rw [h_alg2] at h_mul2
    exact h_h.trans h_mul2
  have h_norm_le : ‖φ 1 - φ 0‖ ≤ K 1 :=
    norm_sub_le_of_hasDerivAt_boundary hφ hKcont hKderiv hK0 hbound
  have hK1_le : K 1 ≤ M * slowIntegralConstant e := by
    dsimp [K, C, slowIntegralConstant]
    have he_not_neg : ¬(e < 0) := by linarith
    rw [if_neg he_not_neg]
    have ha_rpow_pos : 0 ≤ a ^ e := Real.rpow_nonneg ha.le e
    have h_diff_le : (a + (1 : ℝ) * b) ^ e - a ^ e ≤ (a + (1 : ℝ) * b) ^ e := by linarith
    have h_ab_le : a + (1 : ℝ) * b ≤ 2 * B := by
      have : a + (1 : ℝ) * b = a + b := by ring
      rw [this]
      exact hB
    have hab_nonneg : 0 ≤ a + (1 : ℝ) * b := by linarith
    have h_pow_le : (a + (1 : ℝ) * b) ^ e ≤ (2 * B) ^ e :=
      Real.rpow_le_rpow hab_nonneg h_ab_le he.le
    have h2B_pow : (2 * B) ^ e = (2 : ℝ) ^ e * B ^ e :=
      Real.mul_rpow (by norm_num) hB_pos.le
    rw [h2B_pow] at h_pow_le
    have h_step1 : (a + (1 : ℝ) * b) ^ e - a ^ e ≤ (2 : ℝ) ^ e * B ^ e :=
      h_diff_le.trans h_pow_le
    have hc_nonneg : 0 ≤ c_pos := le_trans (Real.rpow_nonneg (by norm_num) (e - 1)) (le_max_left _ _)
    have hBe_pos : 0 < B ^ e := Real.rpow_pos_of_pos hB_pos e
    have hC_nonneg : 0 ≤ C := div_nonneg (mul_nonneg hM hc_nonneg) (mul_nonneg he.le hBe_pos.le)
    have h_step2 : C * ((a + (1 : ℝ) * b) ^ e - a ^ e) ≤ C * ((2 : ℝ) ^ e * B ^ e) :=
      mul_le_mul_of_nonneg_left h_step1 hC_nonneg
    have h_cancel : C * ((2 : ℝ) ^ e * B ^ e) = M * (c_pos * 2 ^ e / e) := by
      dsimp [C]
      have hBe_ne : B ^ e ≠ 0 := ne_of_gt hBe_pos
      calc
        M * c_pos / (e * B ^ e) * ((2 : ℝ) ^ e * B ^ e) =
            (M * (c_pos * 2 ^ e / e)) * (B ^ e / B ^ e) := by ring
        _ = (M * (c_pos * 2 ^ e / e)) * 1 := by rw [div_self hBe_ne]
        _ = M * (c_pos * 2 ^ e / e) := by ring
    rw [h_cancel] at h_step2
    exact h_step2
  exact h_norm_le.trans hK1_le

/- Proof sketch. Put `N τ = a + τ b`. Positive `e`: `(g/B)^e / g = g^(e-1) / B^e ≤
max (2^(e-1)) (5^(1-e)) N^(e-1) / B^e` (monotonicity of `rpow` in the base, separately for
`e ≥ 1` and `e < 1`); the boundary function `K τ = M c₊ (N τ ^ e - a ^ e) / (e B^e)` with
`c₊ = max …` has derivative `M c₊ N^(e-1) b / B^e ≥ ‖h τ‖` and `K 1 ≤ M c₊ (2B)^e / (e B^e)`.
Negative `e = -r`: `(a/g)^r / g ≤ 5^(r+1) a^r N^(-r-1)` and `K τ = M 5^(r+1) a^r (a^(-r) -
N τ^(-r)) / r ≤ M 5^(r+1) / r`. Conclude with
`image_norm_le_of_norm_deriv_right_le_deriv_boundary` applied to `τ ↦ φ τ - φ 0` on
`[0, 1]` (continuity from `hφ`). -/
/-- The variation of a function whose derivative is bounded by a slow profile
power along a segment of moduli is bounded by a constant of the exponent.
Source: `06-additive.tex:146–158` (the slow integral estimate). -/
theorem slow_integral_le {a b B : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hB : a + b ≤ 2 * B) {e : ℝ}
    (he : e ≠ 0) {g : ℝ → ℝ} (hg : ∀ τ ∈ Icc (0 : ℝ) 1, (a + τ * b) / 5 ≤ g τ ∧ g τ ≤ 2 * (a + τ * b))
    {φ h : ℝ → ℂ} (hφ : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt φ (h τ) τ) {M : ℝ} (hM : 0 ≤ M)
    (hh : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖h τ‖ ≤ M * (if e < 0 then (a / g τ) ^ (-e) else (g τ / B) ^ e) * b / g τ) :
    ‖φ 1 - φ 0‖ ≤ M * slowIntegralConstant e := by
  rcases lt_or_gt_of_ne he with he_neg | he_pos
  · exact slow_integral_le_of_neg ha hb he_neg hg hφ hM hh
  · exact slow_integral_le_of_pos ha hb hB he_pos hg hφ hM hh

end Hilbert16.AdditiveA
