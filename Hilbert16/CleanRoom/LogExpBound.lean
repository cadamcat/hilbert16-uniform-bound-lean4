import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.EliminationNumerics.MonomialTools
/-! # Exponentiation of a triangular row

A bound on the anchor scale and a vanishing displacement of its
logarithm give a bound throughout the prescribed ball. The chain rule
then bounds all the required derivatives of the scale there.
Source: `05-elimination.tex:120–131,156–173,508–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LogJetBound

open Filter Set Metric
open scoped Topology Nat ContDiff
open Hilbert16.Blueprint Hilbert16.EliminationNumerics

variable {n k : ℕ} {S : ℕ → Set (Space n)} {w : ℕ → ℝ} {f : Space n → ℝ}

theorem exp_of_bound (h : LogJetBound S w k f)
    {U : Set (Space n)} (op : IsOpen U) (smooth : ContDiffOn ℝ ⊤ f U)
    (inside : ∀ᶠ i in atTop, S i ⊆ U)
    {B : ℝ} (hB : 0 ≤ B)
    (val : ∀ᶠ i in atTop, ∀ x ∈ S i, Real.exp (f x) ≤ B * (1 + |Real.log (w i)|)) :
    LogJetBound S w k (Real.exp ∘ f) := by
  obtain ⟨K, hK, N, jets⟩ := h
  refine ⟨(k ! : ℝ) * B * (K + 1) ^ k, by positivity, 1 + N * k, ?_⟩
  filter_upwards [inside, val, jets] with i hi hv hj x hx j _ high
  let L := 1 + |Real.log (w i)|
  let D := (K + 1) * L ^ N
  have one : 1 ≤ L := le_add_of_nonneg_right (abs_nonneg _)
  have hD : 1 ≤ D :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hK) (one_le_pow₀ one)
  have hs : ∀ l, 1 ≤ l → l ≤ j → ‖iteratedFDerivWithin ℝ l f U x‖ ≤ D ^ l := by
    intro l lo up
    rw [iteratedFDerivWithin_of_isOpen _ op (hi hx)]
    exact (hj x hx l lo (up.trans high)).trans
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le)
        (pow_nonneg (zero_le_one.trans one) N)).trans (le_self_pow₀ hD (by omega)))
  have cmp := norm_iteratedFDerivWithin_comp_le (g := Real.exp) (f := f) (n := j)
    (N := ⊤) Real.contDiff_exp.contDiffOn smooth (by simp) uniqueDiffOn_univ op.uniqueDiffOn
    (mapsTo_univ _ _) (hi hx) (C := B * L) (fun l _ => by
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_exp]
      exact hv x hx) hs
  rw [← iteratedFDerivWithin_of_isOpen _ op (hi hx)]
  calc ‖iteratedFDerivWithin ℝ j (Real.exp ∘ f) U x‖
      ≤ j ! * (B * L) * D ^ j := cmp
    _ ≤ k ! * (B * L) * D ^ k := by
      have hf : ((j ! : ℕ) : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast Nat.factorial_le high
      have hd : D ^ j ≤ D ^ k := pow_le_pow_right₀ hD high
      have pos : 0 ≤ B * L := mul_nonneg hB (zero_le_one.trans one)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hf pos) hd
        (pow_nonneg (zero_le_one.trans hD) _) (by positivity)
    _ = (k ! : ℝ) * B * (K + 1) ^ k * L ^ (1 + N * k) := by
      rw [pow_add, pow_one, pow_mul]
      unfold D
      rw [mul_pow]
      ring

theorem exp_at_center {z : ℕ → Space n} {c : ℝ} {p : ℕ} (h : LogJetBound S w k f)
    {U : Set (Space n)} (op : IsOpen U) (smooth : ContDiffOn ℝ ⊤ f U)
    (inside : ∀ᶠ i in atTop, S i ⊆ U)
    (pos : ∀ᶠ i in atTop, 0 < w i) (lim : Tendsto w atTop (𝓝 0)) (power : 1 ≤ p)
    (one : 1 ≤ k)
    (balls : ∀ᶠ i in atTop, Convex ℝ (S i) ∧ z i ∈ S i ∧ S i ⊆ ball (z i) (c * w i ^ p))
    {B : ℝ} (hB : 0 ≤ B)
    (val : ∀ᶠ i in atTop, Real.exp (f (z i)) ≤ B * (1 + |Real.log (w i)|)) :
    LogJetBound S w k (Real.exp ∘ f) := by
  have step := h.variation pos lim power one balls
    (inside.mono fun _ hi x hx => (smooth.contDiffAt (op.mem_nhds (hi hx))).differentiableAt
      (by simp)) (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  refine h.exp_of_bound op smooth inside (B := 2 * B) (by positivity) ?_
  filter_upwards [step, val] with i hs hv x hx
  have le : f x ≤ Real.log 2 + f (z i) := sub_le_iff_le_add.mp (abs_le.mp (hs x hx)).2
  calc Real.exp (f x) ≤ Real.exp (Real.log 2 + f (z i)) := Real.exp_le_exp.mpr le
    _ = 2 * Real.exp (f (z i)) := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ 2 * B * (1 + |Real.log (w i)|) := by rw [mul_assoc]; gcongr

#print axioms exp_of_bound
#print axioms exp_at_center

end Hilbert16.CleanRoom.LogJetBound
