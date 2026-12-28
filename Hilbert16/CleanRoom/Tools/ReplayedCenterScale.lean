import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.WidthScale
/-! # The width of a replayed center against the width of its block

Two vanishing positive scales with comparable logarithms are powers of each
other: a fixed power of the first stays below any given power of the second. A
visible scalar stays above a fixed power of the numerical width, so along a
clock its size, cut at one, stays above a fixed power of every vanishing scale
whose logarithm is comparable with that of the width along the clock. This is
the comparison of the width of a member with the size of the distinguished
scalar of its block, fixed before the record accuracy.
Source: `05-elimination.tex:593–605,636–673,818–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- A fixed power of a vanishing positive scale stays below a given power of a
vanishing positive scale with a comparable logarithm. -/
theorem ComparableLogs.pow_le_pow {ω δ : ℕ → ℝ} (h : ComparableLogs ω δ) (K : ℕ)
    (ωpos : ∀ᶠ a in atTop, 0 < ω a) (ωsmall : Tendsto ω atTop (𝓝 0))
    (δpos : ∀ᶠ a in atTop, 0 < δ a) (δsmall : Tendsto δ atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ᶠ a in atTop, ω a ^ N ≤ δ a ^ K := by
  obtain ⟨c, K', hc, _, ev⟩ := h
  refine ⟨⌈(K : ℝ) / c⌉₊, ?_⟩
  filter_upwards [ev, ωpos, ωsmall.eventually (gt_mem_nhds zero_lt_one), δpos,
    δsmall.eventually (gt_mem_nhds zero_lt_one)] with a hlog hω hω₁ hδ hδ₁
  have logω : |Real.log (ω a)| = -Real.log (ω a) := abs_of_neg (Real.log_neg hω hω₁)
  have logδ : |Real.log (δ a)| = -Real.log (δ a) := abs_of_neg (Real.log_neg hδ hδ₁)
  have hN : (K : ℝ) / c ≤ (⌈(K : ℝ) / c⌉₊ : ℕ) := Nat.le_ceil _
  have hc0 : c ≠ 0 := hc.ne'
  have key : (K : ℝ) * |Real.log (δ a)| ≤ (⌈(K : ℝ) / c⌉₊ : ℕ) * |Real.log (ω a)| := by
    have eq : (K : ℝ) * |Real.log (δ a)| = (K / c) * (c * |Real.log (δ a)|) := by
      field_simp
    rw [eq]
    exact mul_le_mul hN hlog.1 (mul_nonneg hc.le (abs_nonneg _)) (Nat.cast_nonneg _)
  rw [← Real.log_le_log_iff (pow_pos hω _) (pow_pos hδ _), Real.log_pow, Real.log_pow]
  rw [logω, logδ] at key
  linarith

/-- A visible scalar, cut at one, stays above a fixed power of the numerical
width. -/
theorem Visible.min_lower {θ : NumericalWidth} {v : ℕ → ℝ} (seen : Visible θ v) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ a in atTop, θ.value a ^ K ≤ min 1 |v a| := by
  obtain ⟨K, hK, ev⟩ := seen
  refine ⟨K, hK, ?_⟩
  filter_upwards [ev] with a ha
  exact le_min (pow_le_one₀ (θ.positive a).le (θ.small a)) ha

/-- Along a clock, a visible scalar cut at one is positive and at most one. -/
theorem Visible.min_unit {θ : NumericalWidth} {v : ℕ → ℝ} (seen : Visible θ v) {clock : ℕ → ℕ}
    (hclock : Tendsto clock atTop atTop) :
    ∀ᶠ a in atTop, 0 < min 1 |v (clock a)| ∧ min 1 |v (clock a)| ≤ 1 := by
  obtain ⟨K, _, ev⟩ := seen.min_lower
  filter_upwards [hclock.eventually ev] with a ha
  exact ⟨lt_of_lt_of_le (pow_pos (θ.positive _) K) ha, min_le_left _ _⟩

/-- A vanishing positive scale whose logarithm is comparable with that of the
numerical width along a clock has a fixed power below a visible scalar along
that clock, cut at one. -/
theorem Visible.scale_below {θ : NumericalWidth} {v : ℕ → ℝ} (seen : Visible θ v) {clock : ℕ → ℕ}
    (hclock : Tendsto clock atTop atTop) {ω : ℕ → ℝ} (comparable : ComparableLogs ω (θ.value ∘ clock))
    (ωpos : ∀ᶠ a in atTop, 0 < ω a) (ωsmall : Tendsto ω atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ᶠ a in atTop, 0 < ω a ∧ ω a ≤ 1 ∧ ω a ^ N ≤ min 1 |v (clock a)| := by
  obtain ⟨K, _, ev⟩ := seen.min_lower
  obtain ⟨N, hN⟩ := comparable.pow_le_pow K ωpos ωsmall
    (Eventually.of_forall fun a => θ.positive (clock a)) (θ.tends_zero.comp hclock)
  refine ⟨N, ?_⟩
  filter_upwards [hN, ωpos, ωsmall.eventually (gt_mem_nhds zero_lt_one), hclock.eventually ev]
    with a ha hω hω₁ hv
  exact ⟨hω, hω₁.le, ha.trans hv⟩

#print axioms ComparableLogs.pow_le_pow
#print axioms Visible.min_lower
#print axioms Visible.min_unit
#print axioms Visible.scale_below

end Hilbert16.CleanRoom
