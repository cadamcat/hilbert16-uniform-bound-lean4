import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveA.Pending.SlowIntegral
/-! # Integrals of sums of slow profiles along an action segment -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set

private def slowTermAntideriv (a b B : ℝ) (e : ℝ) (τ : ℝ) : ℝ :=
  if e < 0 then
    ((5 : ℝ) ^ (1 - e) * a ^ (-e) / (-e)) * (a ^ e - (a + τ * b) ^ e)
  else
    (max ((2 : ℝ) ^ (e - 1)) ((5 : ℝ) ^ (1 - e)) / (e * B ^ e)) * ((a + τ * b) ^ e - a ^ e)

private def slowTermDeriv (a b B : ℝ) (e : ℝ) (τ : ℝ) : ℝ :=
  if e < 0 then
    (5 : ℝ) ^ (1 - e) * a ^ (-e) * (a + τ * b) ^ (e - 1) * b
  else
    (max ((2 : ℝ) ^ (e - 1)) ((5 : ℝ) ^ (1 - e))) * (a + τ * b) ^ (e - 1) * b / B ^ e

private lemma slowTermAntideriv_zero (a b B e : ℝ) : slowTermAntideriv a b B e 0 = 0 := by
  dsimp [slowTermAntideriv]
  split_ifs with he
  · have : a + (0 : ℝ) * b = a := by ring
    rw [this, sub_self, mul_zero]
  · have : a + (0 : ℝ) * b = a := by ring
    rw [this, sub_self, mul_zero]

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

private lemma hasDerivAt_slowTermAntideriv {a b B : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {e : ℝ} (he : e ≠ 0)
    (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (slowTermAntideriv a b B e) (slowTermDeriv a b B e τ) τ := by
  have hN : 0 < a + τ * b := by linarith [mul_nonneg hτ.1 hb]
  by_cases he_neg : e < 0
  · let C := (5 : ℝ) ^ (1 - e) * a ^ (-e) / (-e)
    have h_fun : slowTermAntideriv a b B e = fun t => C * (a ^ e - (a + t * b) ^ e) := by
      ext t
      dsimp [slowTermAntideriv, C]
      simp only [he_neg, ↓reduceIte]
    have h_deriv : slowTermDeriv a b B e τ =
        (5 : ℝ) ^ (1 - e) * a ^ (-e) * (a + τ * b) ^ (e - 1) * b := by
      dsimp [slowTermDeriv]
      simp only [he_neg, ↓reduceIte]
    rw [h_fun, h_deriv]
    have h1 := hasDerivAt_linear_rpow a b e τ hN
    have h2 := (hasDerivAt_const τ (a ^ e)).sub h1
    have h_sub : (0 : ℝ) - e * (a + τ * b) ^ (e - 1) * b =
        (-e) * ((a + τ * b) ^ (e - 1) * b) := by ring
    rw [h_sub] at h2
    have h3 := h2.const_mul C
    have hne : -e ≠ 0 := neg_ne_zero.mpr he
    have h_alg : C * ((-e) * ((a + τ * b) ^ (e - 1) * b)) =
        (5 : ℝ) ^ (1 - e) * a ^ (-e) * (a + τ * b) ^ (e - 1) * b := by
      dsimp [C]
      have : (5 : ℝ) ^ (1 - e) * a ^ (-e) / (-e) * ((-e) * ((a + τ * b) ^ (e - 1) * b)) =
          ((5 : ℝ) ^ (1 - e) * a ^ (-e) * ((a + τ * b) ^ (e - 1) * b)) * ((-e) / (-e)) := by ring
      rw [this, div_self hne, mul_one]
      ring
    rw [h_alg] at h3
    exact h3
  · let c_pos := max ((2 : ℝ) ^ (e - 1)) ((5 : ℝ) ^ (1 - e))
    let C := c_pos / (e * B ^ e)
    have h_fun : slowTermAntideriv a b B e = fun t => C * ((a + t * b) ^ e - a ^ e) := by
      ext t
      dsimp [slowTermAntideriv, C, c_pos]
      simp only [he_neg, ↓reduceIte]
    have h_deriv : slowTermDeriv a b B e τ =
        c_pos * (a + τ * b) ^ (e - 1) * b / B ^ e := by
      dsimp [slowTermDeriv, c_pos]
      simp only [he_neg, ↓reduceIte]
    rw [h_fun, h_deriv]
    have h1 := hasDerivAt_linear_rpow a b e τ hN
    have h2 := h1.sub_const (a ^ e)
    have h3 := h2.const_mul C
    have h_alg : C * (e * (a + τ * b) ^ (e - 1) * b) =
        c_pos * (a + τ * b) ^ (e - 1) * b / B ^ e := by
      dsimp [C]
      have : c_pos / (e * B ^ e) * (e * (a + τ * b) ^ (e - 1) * b) =
          (c_pos * ((a + τ * b) ^ (e - 1) * b) / B ^ e) * (e / e) := by ring
      rw [this, div_self he, mul_one]
      ring
    rw [h_alg] at h3
    exact h3

private lemma slowTermAntideriv_one_le {a b B : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hB : a + b ≤ 2 * B)
    {e : ℝ} (he : e ≠ 0) :
    slowTermAntideriv a b B e 1 ≤ slowIntegralConstant e := by
  by_cases he_neg : e < 0
  · dsimp [slowTermAntideriv, slowIntegralConstant]
    simp only [he_neg, ↓reduceIte]
    have hab_pos : 0 < a + (1 : ℝ) * b := by linarith
    have hrpow_pos : 0 < (a + (1 : ℝ) * b) ^ e := Real.rpow_pos_of_pos hab_pos e
    have h_diff_le : a ^ e - (a + (1 : ℝ) * b) ^ e ≤ a ^ e := by linarith
    have hC_pos : 0 ≤ (5 : ℝ) ^ (1 - e) * a ^ (-e) / (-e) := by
      refine div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg ha.le _)) (by linarith)
    have h_prod_le : ((5 : ℝ) ^ (1 - e) * a ^ (-e) / (-e)) * (a ^ e - (a + (1 : ℝ) * b) ^ e) ≤
        ((5 : ℝ) ^ (1 - e) * a ^ (-e) / (-e)) * a ^ e :=
      mul_le_mul_of_nonneg_left h_diff_le hC_pos
    have h_cancel : a ^ (-e) * a ^ e = 1 := by
      rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
    have h_alg3 : ((5 : ℝ) ^ (1 - e) * a ^ (-e) / (-e)) * a ^ e =
        (5 : ℝ) ^ (1 - e) / (-e) := by
      calc
        ((5 : ℝ) ^ (1 - e) * a ^ (-e) / (-e)) * a ^ e =
            ((5 : ℝ) ^ (1 - e) / (-e)) * (a ^ (-e) * a ^ e) := by ring
        _ = ((5 : ℝ) ^ (1 - e) / (-e)) * 1 := by rw [h_cancel]
        _ = (5 : ℝ) ^ (1 - e) / (-e) := by ring
    rw [h_alg3] at h_prod_le
    exact h_prod_le
  · dsimp [slowTermAntideriv, slowIntegralConstant]
    simp only [he_neg, ↓reduceIte]
    have he_pos : 0 < e := lt_of_le_of_ne (not_lt.mp he_neg) he.symm
    have hB_pos : 0 < B := by linarith
    let c_pos := max ((2 : ℝ) ^ (e - 1)) ((5 : ℝ) ^ (1 - e))
    have ha_rpow_pos : 0 ≤ a ^ e := Real.rpow_nonneg ha.le e
    have h_diff_le : (a + (1 : ℝ) * b) ^ e - a ^ e ≤ (a + (1 : ℝ) * b) ^ e := by linarith
    have h_ab_le : a + (1 : ℝ) * b ≤ 2 * B := by
      have : a + (1 : ℝ) * b = a + b := by ring
      rw [this]
      exact hB
    have hab_nonneg : 0 ≤ a + (1 : ℝ) * b := by linarith
    have h_pow_le : (a + (1 : ℝ) * b) ^ e ≤ (2 * B) ^ e :=
      Real.rpow_le_rpow hab_nonneg h_ab_le he_pos.le
    have h2B_pow : (2 * B) ^ e = (2 : ℝ) ^ e * B ^ e :=
      Real.mul_rpow (by norm_num) hB_pos.le
    rw [h2B_pow] at h_pow_le
    have h_step1 : (a + (1 : ℝ) * b) ^ e - a ^ e ≤ (2 : ℝ) ^ e * B ^ e :=
      h_diff_le.trans h_pow_le
    have hc_nonneg : 0 ≤ c_pos := le_trans (Real.rpow_nonneg (by norm_num) (e - 1)) (le_max_left _ _)
    have hBe_pos : 0 < B ^ e := Real.rpow_pos_of_pos hB_pos e
    have hC_nonneg : 0 ≤ c_pos / (e * B ^ e) :=
      div_nonneg hc_nonneg (mul_nonneg he_pos.le hBe_pos.le)
    have h_step2 : (c_pos / (e * B ^ e)) * ((a + (1 : ℝ) * b) ^ e - a ^ e) ≤
        (c_pos / (e * B ^ e)) * ((2 : ℝ) ^ e * B ^ e) :=
      mul_le_mul_of_nonneg_left h_step1 hC_nonneg
    have h_cancel : (c_pos / (e * B ^ e)) * ((2 : ℝ) ^ e * B ^ e) = c_pos * 2 ^ e / e := by
      have hBe_ne : B ^ e ≠ 0 := ne_of_gt hBe_pos
      calc
        c_pos / (e * B ^ e) * ((2 : ℝ) ^ e * B ^ e) =
            (c_pos * 2 ^ e / e) * (B ^ e / B ^ e) := by ring
        _ = (c_pos * 2 ^ e / e) * 1 := by rw [div_self hBe_ne]
        _ = c_pos * 2 ^ e / e := by ring
    rw [h_cancel] at h_step2
    exact h_step2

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

private lemma slow_profile_le_deriv {a b B : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hB : a + b ≤ 2 * B)
    {e : ℝ} (he : e ≠ 0) {g : ℝ → ℝ}
    (hg : ∀ τ ∈ Icc (0 : ℝ) 1, (a + τ * b) / 5 ≤ g τ ∧ g τ ≤ 2 * (a + τ * b))
    (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (if e < 0 then (a / g τ) ^ (-e) else (g τ / B) ^ e) * b / g τ ≤ slowTermDeriv a b B e τ := by
  have hN : 0 < a + τ * b := by linarith [mul_nonneg hτ.1 hb]
  have hgpos : 0 < g τ := by linarith [(hg τ hτ).1]
  have hB_pos : 0 < B := by linarith
  by_cases he_neg : e < 0
  · dsimp [slowTermDeriv]
    simp only [he_neg, ↓reduceIte]
    have h_rew : (a / g τ) ^ (-e) * b / g τ = a ^ (-e) * (g τ) ^ (e - 1) * b := by
      calc
        (a / g τ) ^ (-e) * b / g τ = ((a / g τ) ^ (-e) / g τ) * b := by ring
        _ = (a ^ (-e) * (g τ) ^ (e - 1)) * b := by
          rw [div_rpow_div_self a (g τ) ha.le hgpos e]
        _ = a ^ (-e) * (g τ) ^ (e - 1) * b := by ring
    rw [h_rew]
    have he1 : e - 1 ≤ 0 := by linarith
    have hg_lower : (a + τ * b) / 5 ≤ g τ := (hg τ hτ).1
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
    have ha_pos : 0 ≤ a ^ (-e) := Real.rpow_nonneg ha.le (-e)
    have h_mul1 : a ^ (-e) * (g τ) ^ (e - 1) ≤
        a ^ (-e) * ((5 : ℝ) ^ (1 - e) * (a + τ * b) ^ (e - 1)) :=
      mul_le_mul_of_nonneg_left h_gt_le ha_pos
    have h_mul2 : a ^ (-e) * (g τ) ^ (e - 1) * b ≤
        (a ^ (-e) * ((5 : ℝ) ^ (1 - e) * (a + τ * b) ^ (e - 1))) * b :=
      mul_le_mul_of_nonneg_right h_mul1 hb
    have h_alg2 : (a ^ (-e) * ((5 : ℝ) ^ (1 - e) * (a + τ * b) ^ (e - 1))) * b =
        (5 : ℝ) ^ (1 - e) * a ^ (-e) * (a + τ * b) ^ (e - 1) * b := by ring
    rw [h_alg2] at h_mul2
    exact h_mul2
  · dsimp [slowTermDeriv]
    simp only [he_neg, ↓reduceIte]
    let c_pos := max ((2 : ℝ) ^ (e - 1)) ((5 : ℝ) ^ (1 - e))
    have h_rew : (g τ / B) ^ e * b / g τ = ((g τ) ^ (e - 1) / B ^ e) * b := by
      calc
        (g τ / B) ^ e * b / g τ = ((g τ / B) ^ e / g τ) * b := by ring
        _ = ((g τ) ^ (e - 1) / B ^ e) * b := by
          rw [rpow_div_self (g τ) B hgpos hB_pos.le e]
    rw [h_rew]
    have he_pos : 0 < e := lt_of_le_of_ne (not_lt.mp he_neg) he.symm
    have h_rpow_le : (g τ) ^ (e - 1) ≤ c_pos * (a + τ * b) ^ (e - 1) := by
      by_cases he1 : 1 ≤ e
      · have he_sub : 0 ≤ e - 1 := by linarith
        have hg_upper : g τ ≤ 2 * (a + τ * b) := (hg τ hτ).2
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
        have hg_lower : (a + τ * b) / 5 ≤ g τ := (hg τ hτ).1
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
    have h_mul : ((g τ) ^ (e - 1) / B ^ e) * b ≤
        ((c_pos * (a + τ * b) ^ (e - 1)) / B ^ e) * b :=
      mul_le_mul_of_nonneg_right h_div_le hb
    have h_alg2 : ((c_pos * (a + τ * b) ^ (e - 1)) / B ^ e) * b =
        c_pos * (a + τ * b) ^ (e - 1) * b / B ^ e := by ring
    rw [h_alg2] at h_mul
    exact h_mul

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

/- Proof sketch. As for `slow_integral_le`, with the boundary function the sum over `j` of
the explicit `rpow` antiderivatives `K_j` of the single exponents (each `K_j' ≥` its
profile term, `K_j 1 - K_j 0 ≤ slowIntegralConstant (e j)`), and
`image_norm_le_of_norm_deriv_right_le_deriv_boundary` for `τ ↦ φ τ - φ 0`. -/
/-- The variation of a function whose derivative is bounded by a sum of slow
profile powers along a segment of moduli is bounded by the sum of the
constants of the exponents. Source: `06-additive.tex:146–158`. -/
theorem slow_integral_sum_le {a b B : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hB : a + b ≤ 2 * B) {s : ℕ}
    {e : Fin s → ℝ} (he : ∀ j, e j ≠ 0) {g : ℝ → ℝ}
    (hg : ∀ τ ∈ Icc (0 : ℝ) 1, (a + τ * b) / 5 ≤ g τ ∧ g τ ≤ 2 * (a + τ * b))
    {φ h : ℝ → ℂ} (hφ : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt φ (h τ) τ) {M : ℝ} (hM : 0 ≤ M)
    (hh : ∀ τ ∈ Icc (0 : ℝ) 1, ‖h τ‖ ≤
      M * ∑ j, (if e j < 0 then (a / g τ) ^ (-e j) else (g τ / B) ^ e j) * b / g τ) :
    ‖φ 1 - φ 0‖ ≤ M * ∑ j, slowIntegralConstant (e j) := by
  let K : ℝ → ℝ := fun τ => M * ∑ j, slowTermAntideriv a b B (e j) τ
  let K' : ℝ → ℝ := fun τ => M * ∑ j, slowTermDeriv a b B (e j) τ
  have hKderiv_all : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt K (K' τ) τ := by
    intro τ hτ
    have hsum : HasDerivAt (fun t => ∑ j, slowTermAntideriv a b B (e j) t)
        (∑ j, slowTermDeriv a b B (e j) τ) τ := by
      exact HasDerivAt.fun_sum (u := Finset.univ)
        (fun j _ => hasDerivAt_slowTermAntideriv ha hb (he j) τ hτ)
    exact hsum.const_mul M
  have hKderiv : ∀ τ ∈ Ico (0 : ℝ) 1, HasDerivAt K (K' τ) τ :=
    fun τ hτ => hKderiv_all τ ⟨hτ.1, hτ.2.le⟩
  have hKcont : ContinuousOn K (Icc 0 1) :=
    fun τ hτ => (hKderiv_all τ hτ).continuousAt.continuousWithinAt
  have hK0 : 0 ≤ K 0 := by
    dsimp [K]
    have hz : (∑ j, slowTermAntideriv a b B (e j) 0) = 0 := by
      have : ∀ j : Fin s, slowTermAntideriv a b B (e j) 0 = 0 :=
        fun j => slowTermAntideriv_zero a b B (e j)
      simp only [this, Finset.sum_const_zero]
    rw [hz, mul_zero]
  have hbound : ∀ τ ∈ Ico (0 : ℝ) 1, ‖h τ‖ ≤ K' τ := by
    intro τ hτ
    have hτ_icc : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.le⟩
    have h1 := hh τ hτ_icc
    have hsum_le : ∑ j, (if e j < 0 then (a / g τ) ^ (-e j) else (g τ / B) ^ e j) * b / g τ ≤
        ∑ j, slowTermDeriv a b B (e j) τ := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      exact slow_profile_le_deriv ha hb hB (he j) hg τ hτ_icc
    have hM_le := mul_le_mul_of_nonneg_left hsum_le hM
    dsimp [K']
    exact h1.trans hM_le
  have h_norm_le : ‖φ 1 - φ 0‖ ≤ K 1 :=
    norm_sub_le_of_hasDerivAt_boundary hφ hKcont hKderiv hK0 hbound
  have hK1_le : K 1 ≤ M * ∑ j, slowIntegralConstant (e j) := by
    dsimp [K]
    have hsum_le : ∑ j, slowTermAntideriv a b B (e j) 1 ≤ ∑ j, slowIntegralConstant (e j) := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      exact slowTermAntideriv_one_le ha hb hB (he j)
    exact mul_le_mul_of_nonneg_left hsum_le hM
  exact h_norm_le.trans hK1_le

end Hilbert16.AdditiveA
