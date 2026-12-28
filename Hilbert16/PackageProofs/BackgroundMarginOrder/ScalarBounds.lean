import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! # Finite threshold and power comparisons for angular margins -/

noncomputable section

namespace Hilbert16.PackageProofs.BackgroundMarginOrder

open Set Filter
open scoped Topology

lemma list_le_foldr_max (l : List ℕ) (p : ℕ) (hp : p ∈ l) : p ≤ l.foldr max 0 := by
  induction l with
  | nil => contradiction
  | cons head tail ih =>
    cases hp with
    | head =>
      dsimp [List.foldr]
      exact le_max_left _ _
    | tail _ hmem =>
      dsimp [List.foldr]
      exact le_trans (ih hmem) (le_max_right _ _)

lemma exists_ge_of_tendsto_atTop (f : ℝ → ℝ) (hf : Tendsto f atTop atTop) (b : ℝ) :
    ∃ a : ℝ, ∀ x, a ≤ x → b ≤ f x :=
  tendsto_atTop_atTop.mp hf b

lemma exists_common_ge_fin (m : ℕ) (p : Fin m → ℝ → Prop)
    (hp : ∀ i, ∃ a, ∀ x, a ≤ x → p i x) :
    ∃ a : ℝ, ∀ i x, a ≤ x → p i x := by
  induction m with
  | zero =>
    exact ⟨0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨a_last, ha_last⟩ := hp (Fin.last n)
    obtain ⟨a_init, ha_init⟩ := ih (fun i => p i.castSucc) (fun i => hp i.castSucc)
    refine ⟨max a_init a_last, fun i x hx => ?_⟩
    obtain ⟨i_val, hi⟩ := i
    by_cases h : i_val < n
    · have hx_init : a_init ≤ x := (le_max_left a_init a_last).trans hx
      exact ha_init ⟨i_val, h⟩ x hx_init
    · have hi_eq : i_val = n := by omega
      have heq : (⟨i_val, hi⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hi_eq
      rw [heq]
      have hx_last : a_last ≤ x := (le_max_right a_init a_last).trans hx
      exact ha_last x hx_last

lemma rate_pow_reduction (C width rate : ℝ) (Q : ℕ) (_hQ : 2 ≤ Q) (hrate : 0 < rate) :
    C * rate * (width / rate) ^ Q = C * width ^ Q / rate ^ (Q - 1) := by
  have hne : rate ≠ 0 := hrate.ne'
  have hQ1 : Q = (Q - 1) + 1 := by omega
  have hpow : rate ^ Q = rate ^ (Q - 1) * rate := by
    conv_lhs => rw [hQ1]
    exact pow_succ rate (Q - 1)
  rw [div_pow, hpow, div_mul_eq_div_div]
  calc C * rate * ((width ^ Q / rate ^ (Q - 1)) / rate)
    _ = C * ((width ^ Q / rate ^ (Q - 1)) * (rate / rate)) := by ring
    _ = C * ((width ^ Q / rate ^ (Q - 1)) * 1) := by rw [div_self hne]
    _ = C * width ^ Q / rate ^ (Q - 1) := by ring

lemma le_pow_of_le {x : ℝ} (hx : 1 ≤ x) : ∀ (n : ℕ), 1 ≤ n → x ≤ x ^ n
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := le_pow_of_le hx (n + 1) (by omega)
    have hpow : x ^ (n + 2) = x ^ (n + 1) * x := pow_succ x (n + 1)
    rw [hpow]
    have hx_pos : 0 < x := by linarith
    have hp_pos : 0 < x ^ (n + 1) := pow_pos hx_pos (n + 1)
    nlinarith

lemma rate_bound_le (C width rate ε : ℝ) (Q : ℕ)
    (_hQ : 3 ≤ Q) (hε : 0 < ε) (hrate1 : 1 ≤ rate)
    (hbound : C * width ^ Q / ε ≤ rate) :
    C * width ^ Q / rate ^ (Q - 1) ≤ ε / rate := by
  have hrate_pos : 0 < rate := by linarith
  have hrate_pow_pos : 0 < rate ^ (Q - 1) := pow_pos hrate_pos _
  rw [div_le_div_iff₀ hrate_pow_pos hrate_pos]
  have hQ1 : Q - 1 = (Q - 2) + 1 := by omega
  have hpow : rate ^ (Q - 1) = rate ^ (Q - 2) * rate := by
    conv_lhs => rw [hQ1]
    exact pow_succ rate (Q - 2)
  rw [hpow]
  have h1 : C * width ^ Q ≤ ε * rate := by
    rw [div_le_iff₀ hε] at hbound
    linarith
  have h2 : rate ≤ rate ^ (Q - 2) := le_pow_of_le hrate1 (Q - 2) (by omega)
  have h3 : C * width ^ Q * rate ≤ (ε * rate) * rate :=
    mul_le_mul_of_nonneg_right h1 (by linarith)
  have h4 : (ε * rate) * rate ≤ (ε * rate ^ (Q - 2)) * rate :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  calc (C * width ^ Q) * rate
    _ ≤ (ε * rate) * rate := h3
    _ ≤ (ε * rate ^ (Q - 2)) * rate := h4
    _ = ε * (rate ^ (Q - 2) * rate) := by ring

lemma pow_le_pow_of_le_base {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ n : ℕ, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := pow_le_pow_of_le_base ha hab n
    have hb : 0 ≤ b := ha.trans hab
    have hb_pow : 0 ≤ b ^ n := pow_nonneg hb n
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih hab ha hb_pow

lemma one_le_pow_of_one_le {a : ℝ} (ha : 1 ≤ a) : ∀ n : ℕ, 1 ≤ a ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_le_pow_of_one_le ha n
    rw [pow_succ]
    calc 1 = 1 * 1 := by ring
      _ ≤ a ^ n * a := mul_le_mul ih ha (by linarith) (by linarith [ih])

lemma pow_le_pow_of_le_exp {a : ℝ} (ha : 1 ≤ a) {m n : ℕ} (hmn : m ≤ n) :
    a ^ m ≤ a ^ n := by
  have hdiff : n = m + (n - m) := by omega
  conv_rhs => rw [hdiff]
  rw [pow_add]
  have h_one_le : 1 ≤ a ^ (n - m) := one_le_pow_of_one_le ha (n - m)
  have ha_pow_pos : 0 ≤ a ^ m := pow_nonneg (by linarith) m
  calc a ^ m = a ^ m * 1 := by ring
    _ ≤ a ^ m * a ^ (n - m) := mul_le_mul_of_nonneg_left h_one_le ha_pow_pos

lemma ref_log_bound_le (C width r ε : ℝ) (Q power max_p : ℕ)
    (hC : 0 < C) (hwidth : 0 < width) (hε : 0 < ε)
    (_hQ : max_p + 3 ≤ Q) (hpower : power ≤ max_p)
    (hr1 : 1 ≤ r)
    (hr_bound : C * width ^ Q * 2 ^ (Q - 1 + max_p) / ε ≤ r) :
    C * width ^ Q * 2 ^ (Q - 1) / r ^ (Q - 1) ≤ ε / (1 + r) ^ power := by
  have hr_pos : 0 < r := by linarith
  have hr_pow_pos : 0 < r ^ (Q - 1) := pow_pos hr_pos _
  have h1r_pos : 0 < (1 + r) ^ power := pow_pos (by linarith) _
  rw [div_le_div_iff₀ hr_pow_pos h1r_pos]
  have h1r_le : 1 + r ≤ 2 * r := by linarith
  have h_pow1r : (1 + r) ^ power ≤ (2 * r) ^ power :=
    pow_le_pow_of_le_base (by linarith) h1r_le power
  rw [mul_pow] at h_pow1r
  have h_2_pow : (2 : ℝ) ^ (Q - 1) * (2 : ℝ) ^ power = (2 : ℝ) ^ (Q - 1 + power) := by
    rw [← pow_add]
  have h_exp_le : Q - 1 + power ≤ Q - 1 + max_p := by omega
  have h_2_le : (2 : ℝ) ^ (Q - 1 + power) ≤ 2 ^ (Q - 1 + max_p) :=
    pow_le_pow_of_le_exp (by linarith) h_exp_le
  have h_C_width : 0 ≤ C * width ^ Q := by
    have : 0 < width ^ Q := pow_pos hwidth Q
    nlinarith
  have h_bound_mul : C * width ^ Q * (2 : ℝ) ^ (Q - 1 + max_p) ≤ ε * r := by
    rw [div_le_iff₀ hε] at hr_bound
    linarith
  have h_power_add : r * r ^ power = r ^ (power + 1) := by
    rw [pow_succ', mul_comm]
  have h_exp_r : power + 1 ≤ Q - 1 := by omega
  have h_r_le : r ^ (power + 1) ≤ r ^ (Q - 1) :=
    pow_le_pow_of_le_exp hr1 h_exp_r
  have h_r_pow_nonneg : 0 ≤ r ^ power := pow_nonneg (by linarith) power
  have h_left_nonneg : 0 ≤ C * width ^ Q * (2 : ℝ) ^ (Q - 1) :=
    mul_nonneg h_C_width (pow_nonneg (by linarith) _)
  calc (C * width ^ Q * (2 : ℝ) ^ (Q - 1)) * (1 + r) ^ power
    _ ≤ (C * width ^ Q * (2 : ℝ) ^ (Q - 1)) * ((2 : ℝ) ^ power * r ^ power) :=
      mul_le_mul_of_nonneg_left h_pow1r h_left_nonneg
    _ = (C * width ^ Q * ((2 : ℝ) ^ (Q - 1) * (2 : ℝ) ^ power)) * r ^ power := by ring
    _ = (C * width ^ Q * (2 : ℝ) ^ (Q - 1 + power)) * r ^ power := by rw [h_2_pow]
    _ ≤ (C * width ^ Q * (2 : ℝ) ^ (Q - 1 + max_p)) * r ^ power := by
      refine mul_le_mul_of_nonneg_right ?_ h_r_pow_nonneg
      exact mul_le_mul_of_nonneg_left h_2_le h_C_width
    _ ≤ (ε * r) * r ^ power := by
      exact mul_le_mul_of_nonneg_right h_bound_mul h_r_pow_nonneg
    _ = ε * (r * r ^ power) := by ring
    _ = ε * r ^ (power + 1) := by rw [h_power_add]
    _ ≤ ε * r ^ (Q - 1) :=
      mul_le_mul_of_nonneg_left h_r_le (by linarith)

lemma rate_to_ref_log_le (C width rate ref : ℝ) (Q : ℕ)
    (hC : 0 ≤ C) (hwidth : 0 ≤ width)
    (href_pos : 0 < ref)
    (h_first : ref / 2 ≤ rate) :
    C * width ^ Q / rate ^ (Q - 1) ≤ C * width ^ Q * (2 : ℝ) ^ (Q - 1) / ref ^ (Q - 1) := by
  have href2_pos : 0 < ref / 2 := by linarith
  have hrate_pos : 0 < rate := by linarith
  have h_pow_le : (ref / 2) ^ (Q - 1) ≤ rate ^ (Q - 1) :=
    pow_le_pow_of_le_base (by linarith) h_first (Q - 1)
  have h_ref2_pow_pos : 0 < (ref / 2) ^ (Q - 1) := pow_pos href2_pos _
  have h_rate_pow_pos : 0 < rate ^ (Q - 1) := pow_pos hrate_pos _
  have h_inv_le : 1 / rate ^ (Q - 1) ≤ 1 / (ref / 2) ^ (Q - 1) :=
    one_div_le_one_div_of_le h_ref2_pow_pos h_pow_le
  have h_div_pow : (ref / 2) ^ (Q - 1) = ref ^ (Q - 1) / (2 : ℝ) ^ (Q - 1) :=
    div_pow ref 2 (Q - 1)
  rw [h_div_pow, one_div_div] at h_inv_le
  have h_Cw_nonneg : 0 ≤ C * width ^ Q := mul_nonneg hC (pow_nonneg hwidth Q)
  calc C * width ^ Q / rate ^ (Q - 1)
    _ = (C * width ^ Q) * (1 / rate ^ (Q - 1)) := by ring
    _ ≤ (C * width ^ Q) * ((2 : ℝ) ^ (Q - 1) / ref ^ (Q - 1)) :=
      mul_le_mul_of_nonneg_left h_inv_le h_Cw_nonneg
    _ = C * width ^ Q * (2 : ℝ) ^ (Q - 1) / ref ^ (Q - 1) := by ring

end Hilbert16.PackageProofs.BackgroundMarginOrder
