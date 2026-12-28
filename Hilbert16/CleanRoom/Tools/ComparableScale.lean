import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # A visible scale lies above a power of a comparable width

A scale visible against a floor is at least a fixed power of the floor. A width
whose logarithm is comparable with that of the floor is at most a fixed real
power of the floor. So the scale is at least a fixed power of the width.
Source: `05-elimination.tex:593–605,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Real

/-- Two numbers in the unit interval with comparable logarithms: a natural
power of the first lies below a natural power of the second once the exponents
compare. -/
theorem pow_le_pow_of_log_comparable {w δ c : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hc : 0 < c) (h : c * |log δ| ≤ |log w|) {K s : ℕ} (hs : (K : ℝ) ≤ c * s) : w ^ s ≤ δ ^ K := by
  have lw : log w ≤ 0 := log_nonpos hw.le hw1
  have lδ : log δ ≤ 0 := log_nonpos hδ.le hδ1
  rw [abs_of_nonpos lw, abs_of_nonpos lδ] at h
  have base : log w ≤ c * log δ := by linarith
  have scaled : (s : ℝ) * log w ≤ (K : ℝ) * log δ := by
    have step1 : (s : ℝ) * log w ≤ (s : ℝ) * (c * log δ) :=
      mul_le_mul_of_nonneg_left base (Nat.cast_nonneg s)
    have step2 : (s : ℝ) * (c * log δ) ≤ (K : ℝ) * log δ := by
      have : (K : ℝ) * log δ - (s : ℝ) * (c * log δ) = (c * s - K) * (- log δ) := by ring
      have nonneg : 0 ≤ (c * s - K) * (- log δ) := mul_nonneg (by linarith) (by linarith)
      linarith
    exact step1.trans step2
  have pw : 0 < w ^ s := pow_pos hw s
  have pδ : 0 < δ ^ K := pow_pos hδ K
  rw [← log_le_log_iff pw pδ, log_pow, log_pow]
  exact scaled

/-- A scale visible against a floor lies above a natural power of a width whose
logarithm is comparable with that of the floor. -/
theorem visible_above_power {ρ δ v : ℕ → ℝ} (vis : ∃ K : ℕ, 0 < K ∧ ∀ᶠ a in atTop, δ a ^ K ≤ |v a|)
    (cmp : ComparableLogs ρ δ) (unitρ : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1)
    (unitδ : ∀ᶠ a in atTop, 0 < δ a ∧ δ a ≤ 1) :
    ∃ s : ℕ, ∀ᶠ a in atTop, ρ a ^ s ≤ |v a| := by
  obtain ⟨K, -, ev⟩ := vis
  obtain ⟨c, K', hc, _, logs⟩ := cmp
  refine ⟨⌈(K : ℝ) / c⌉₊, ?_⟩
  have hs : (K : ℝ) ≤ c * (⌈(K : ℝ) / c⌉₊ : ℕ) := by
    have le := Nat.le_ceil ((K : ℝ) / c)
    rw [div_le_iff₀ hc] at le
    linarith
  filter_upwards [ev, logs, unitρ, unitδ] with a ha hl hρ hδ
  exact (pow_le_pow_of_log_comparable hρ.1 hρ.2 hδ.1 hδ.2 hc hl.1 hs).trans ha

/-- The same for a positive visible scale, in the form of a change of scale. -/
theorem visible_scale_change {ρ δ v : ℕ → ℝ} (vis : ∃ K : ℕ, 0 < K ∧ ∀ᶠ a in atTop, δ a ^ K ≤ |v a|)
    (cmp : ComparableLogs ρ δ) (unitρ : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1)
    (unitδ : ∀ᶠ a in atTop, 0 < δ a ∧ δ a ≤ 1) (pos : ∀ᶠ a in atTop, 0 < v a) :
    ∃ s : ℕ, ∀ᶠ a in atTop, 0 < ρ a ∧ 1 * ρ a ^ s ≤ v a := by
  obtain ⟨s, ev⟩ := visible_above_power vis cmp unitρ unitδ
  refine ⟨s, ?_⟩
  filter_upwards [ev, pos, unitρ] with a ha hv hρ
  refine ⟨hρ.1, ?_⟩
  rw [one_mul, ← abs_of_pos hv]
  exact ha

#print axioms pow_le_pow_of_log_comparable
#print axioms visible_above_power
#print axioms visible_scale_change

end Hilbert16.CleanRoom
