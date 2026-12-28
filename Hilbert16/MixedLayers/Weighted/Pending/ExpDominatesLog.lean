import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
noncomputable section

namespace Hilbert16.MixedLayers

open Filter
open scoped Topology

private theorem eventually_const_mul_one_add_pow_le_exp (C : ℝ) (P : ℕ) :
    ∀ᶠ y : ℝ in atTop, C * (1 + y) ^ P ≤ Real.exp y := by
  have h1 : Tendsto (fun y : ℝ => (1 + y) ^ P * Real.exp (-(1 + y))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero P).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h2 := h1.const_mul (C * Real.exp 1 + 1)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 0] with y hy hy0
  have hypos : 0 < Real.exp y := Real.exp_pos y
  have hratio :
      (C * Real.exp 1 + 1) * ((1 + y) ^ P * (Real.exp (-1) * Real.exp (-y))) ≤ 1 := by
    have h := hy.le
    have hexp : Real.exp (-(1 + y)) = Real.exp (-1) * Real.exp (-y) := by
      rw [show -(1 + y) = -1 + -y by ring, Real.exp_add]
    rw [hexp] at h
    exact h
  have hcancel : Real.exp (-y) * Real.exp y = 1 := by
    rw [← Real.exp_add]
    simp
  have hkey :
      (C * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) ≤ Real.exp y := by
    have h := mul_le_mul_of_nonneg_right hratio hypos.le
    have hcancel :
        (C * Real.exp 1 + 1) * ((1 + y) ^ P * (Real.exp (-1) * Real.exp (-y))) * Real.exp y =
          (C * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) := by
      calc
        _ = (C * Real.exp 1 + 1) *
            ((1 + y) ^ P * (Real.exp (-1) * (Real.exp (-y) * Real.exp y))) := by ring
        _ = (C * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) := by rw [hcancel, mul_one]
    rw [hcancel] at h
    simpa using h
  have hpow : 0 ≤ (1 + y) ^ P := by positivity
  have hexp1 : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hident : C * (1 + y) ^ P =
      (C * Real.exp 1) * ((1 + y) ^ P * Real.exp (-1)) := by
    calc
      C * (1 + y) ^ P = C * (1 + y) ^ P * (Real.exp 1 * Real.exp (-1)) := by rw [hexp1, mul_one]
      _ = (C * Real.exp 1) * ((1 + y) ^ P * Real.exp (-1)) := by ring
  have hcoef : C * Real.exp 1 ≤ C * Real.exp 1 + 1 := by linarith
  have hcoef' :
      (C * Real.exp 1) * ((1 + y) ^ P * Real.exp (-1)) ≤
        (C * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) :=
    mul_le_mul_of_nonneg_right hcoef (mul_nonneg hpow (Real.exp_pos _).le)
  exact hident ▸ hcoef'.trans hkey

/-- A logarithm of a polylogarithmically weighted linear function is eventually below any positive multiple of
`exp F / (1 + F) ^ pw`. Source: `08-mixed.tex:651–662`. -/
theorem exists_log_polylog_le_exp (M c eps : ℝ) (pw : ℕ) (hM : 0 ≤ M) (hc : 0 ≤ c) (heps : 0 < eps) :
    ∃ F₀ : ℝ, 1 ≤ F₀ ∧ ∀ F : ℝ, F₀ ≤ F →
      Real.log (2 + M * (F + c) * (1 + Real.log (F + c)) ^ pw) ≤ eps * Real.exp F / (1 + F) ^ pw := by
  let K : ℝ := 1 + M * (1 + c) ^ (pw + 1)
  let P : ℕ := (pw + 1) + pw
  obtain ⟨F₀, hF₀⟩ := Filter.eventually_atTop.1
    (eventually_const_mul_one_add_pow_le_exp (K / eps) P)
  refine ⟨max F₀ 1, le_max_right _ _, ?_⟩
  intro F hF
  have hF1 : 1 ≤ F := le_trans (le_max_right _ _) hF
  have hF0 : 0 ≤ F := by linarith
  let x : ℝ := F + c
  let y : ℝ := 1 + F
  have hx1 : 1 ≤ x := by dsimp [x]; linarith
  have hxpos : 0 < x := by linarith
  have hy1 : 1 ≤ y := by dsimp [y]; linarith
  have hypos : 0 < y := by linarith
  have hlogx : 1 + Real.log x ≤ x := by
    have h := Real.add_one_le_exp (Real.log x)
    rw [Real.exp_log hxpos] at h
    simpa [add_comm] using h
  have hlogx0 : 0 ≤ 1 + Real.log x := by
    have := Real.log_nonneg hx1
    linarith
  have hlogpow : (1 + Real.log x) ^ pw ≤ x ^ pw :=
    pow_le_pow_left₀ hlogx0 hlogx pw
  have hterm : M * x * (1 + Real.log x) ^ pw ≤ M * x ^ (pw + 1) := by
    calc
      M * x * (1 + Real.log x) ^ pw ≤ M * x * x ^ pw :=
        mul_le_mul_of_nonneg_left hlogpow (mul_nonneg hM hxpos.le)
      _ = M * x ^ (pw + 1) := by rw [pow_succ]; ring
  have hargpos : 0 < 2 + M * x * (1 + Real.log x) ^ pw := by positivity
  have hlogarg : Real.log (2 + M * x * (1 + Real.log x) ^ pw) ≤
      1 + M * x ^ (pw + 1) := by
    calc
      Real.log (2 + M * x * (1 + Real.log x) ^ pw) ≤
          (2 + M * x * (1 + Real.log x) ^ pw) - 1 :=
        Real.log_le_sub_one_of_pos hargpos
      _ ≤ 1 + M * x ^ (pw + 1) := by nlinarith [hterm]
  have hscale : x ≤ (1 + c) * y := by
    dsimp [x, y]
    nlinarith [mul_nonneg hF0 hc]
  have hxpow : x ^ (pw + 1) ≤ (1 + c) ^ (pw + 1) * y ^ (pw + 1) := by
    calc
      x ^ (pw + 1) ≤ ((1 + c) * y) ^ (pw + 1) :=
        pow_le_pow_left₀ (by positivity) hscale (pw + 1)
      _ = (1 + c) ^ (pw + 1) * y ^ (pw + 1) := by rw [mul_pow]
  have hMpow : M * x ^ (pw + 1) ≤ M * (1 + c) ^ (pw + 1) * y ^ (pw + 1) := by
    calc
      M * x ^ (pw + 1) ≤ M * ((1 + c) ^ (pw + 1) * y ^ (pw + 1)) :=
        mul_le_mul_of_nonneg_left hxpow hM
      _ = M * (1 + c) ^ (pw + 1) * y ^ (pw + 1) := by ring
  have hyPow1 : 1 ≤ y ^ (pw + 1) := one_le_pow₀ hy1
  have hcoef : 0 ≤ M * (1 + c) ^ (pw + 1) := by positivity
  have hcoefBound : M * (1 + c) ^ (pw + 1) ≤
      M * (1 + c) ^ (pw + 1) * y ^ (pw + 1) := by
    calc
      M * (1 + c) ^ (pw + 1) = M * (1 + c) ^ (pw + 1) * 1 := by ring
      _ ≤ M * (1 + c) ^ (pw + 1) * y ^ (pw + 1) :=
        mul_le_mul_of_nonneg_left hyPow1 hcoef
  have hlogbound :
      Real.log (2 + M * x * (1 + Real.log x) ^ pw) ≤ K * y ^ (pw + 1) := by
    dsimp [K]
    calc
      Real.log (2 + M * x * (1 + Real.log x) ^ pw) ≤ 1 + M * x ^ (pw + 1) := hlogarg
      _ ≤ 1 + M * (1 + c) ^ (pw + 1) * y ^ (pw + 1) := by nlinarith [hMpow]
      _ ≤ (1 + M * (1 + c) ^ (pw + 1)) * y ^ (pw + 1) := by nlinarith [hcoefBound]
  have hlogprod :
      Real.log (2 + M * x * (1 + Real.log x) ^ pw) * y ^ pw ≤ K * y ^ P := by
    dsimp [P]
    calc
      Real.log (2 + M * x * (1 + Real.log x) ^ pw) * y ^ pw ≤
          (K * y ^ (pw + 1)) * y ^ pw :=
        mul_le_mul_of_nonneg_right hlogbound (by positivity)
      _ = K * (y ^ (pw + 1) * y ^ pw) := by ring
      _ = K * y ^ ((pw + 1) + pw) := by rw [← pow_add]
  have hlarge := hF₀ F ((le_max_left F₀ 1).trans hF)
  have hlarge' : K * y ^ P ≤ eps * Real.exp F := by
    have h := mul_le_mul_of_nonneg_left hlarge heps.le
    calc
      K * y ^ P = eps * ((K / eps) * (1 + F) ^ P) := by
        dsimp [y]
        field_simp [ne_of_gt heps]
      _ ≤ eps * Real.exp F := h
  have hprod :
      Real.log (2 + M * x * (1 + Real.log x) ^ pw) * y ^ pw ≤ eps * Real.exp F :=
    hlogprod.trans hlarge'
  have htarget := (le_div_iff₀ (pow_pos hypos pw)).2 hprod
  simpa [x, y] using htarget

end Hilbert16.MixedLayers
