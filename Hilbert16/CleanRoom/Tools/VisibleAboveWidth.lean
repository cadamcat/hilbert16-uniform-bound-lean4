import Hilbert16.CleanRoom.Tools.NegligibleBelowWidth
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # A visible value lies above a power of a comparable width

A value which is bounded below by a power of a floor is bounded below by a
power of every unit width whose logarithm is comparable with that of the
floor.
Source: `05-elimination.tex:233–262,687–708,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter

/-- A value visible against a floor lies above a power of a unit width
whose logarithm is comparable with that of the floor. -/
theorem ComparableLogs.pow_le_of_visible {ρ δ x : ℕ → ℝ} (comp : ComparableLogs ρ δ)
    {M : ℕ} (vis : ∀ᶠ a in atTop, δ a ^ M ≤ |x a|)
    (hρ : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1) (hδ : ∀ᶠ a in atTop, 0 < δ a ∧ δ a ≤ 1) :
    ∃ N : ℕ, ∀ᶠ a in atTop, ρ a ^ N ≤ |x a| := by
  obtain ⟨c,K,hc,_,ev⟩ := comp
  obtain ⟨N,hN⟩ := exists_nat_ge ((M : ℝ) / c)
  refine ⟨N,?_⟩
  filter_upwards [ev,vis,hρ,hδ] with a ha hx hr hd
  refine le_trans ?_ hx
  have lr : Real.log (ρ a) ≤ 0 := Real.log_nonpos hr.1.le hr.2
  have ld : Real.log (δ a) ≤ 0 := Real.log_nonpos hd.1.le hd.2
  rw [abs_of_nonpos lr,abs_of_nonpos ld] at ha
  have hM : (M : ℝ) ≤ N * c := by
    have := (div_le_iff₀ hc).mp hN
    linarith
  have h1 : (N : ℝ) * (c * -Real.log (δ a)) ≤ (N : ℝ) * -Real.log (ρ a) :=
    mul_le_mul_of_nonneg_left ha.1 (Nat.cast_nonneg N)
  have h2 : (M : ℝ) * -Real.log (δ a) ≤ (N * c) * -Real.log (δ a) :=
    mul_le_mul_of_nonneg_right hM (by linarith)
  have key : (N : ℝ) * Real.log (ρ a) ≤ (M : ℝ) * Real.log (δ a) := by nlinarith [h1,h2]
  rw [← Real.log_le_log_iff (pow_pos hr.1 N) (pow_pos hd.1 M),Real.log_pow,Real.log_pow]
  exact key

/-- A nonnegative value visible against a floor along a clock lies above a
power of a unit width comparable with the floor at points which the clock
reaches eventually. -/
theorem ComparableLogs.lower_of_visible {ρ δ x : ℕ → ℝ} {y s τ : ℕ → ℕ}
    (comp : ComparableLogs ρ (δ ∘ y)) (hρ : ∀ᶠ c in atTop, 0 < ρ c ∧ ρ c ≤ 1)
    (hδ : ∀ a, 0 < δ a ∧ δ a ≤ 1) {K : ℕ} (vis : ∀ᶠ a in atTop, δ (s a) ^ K ≤ |x (s a)|)
    (onS : ∀ᶠ c in atTop, y c = s (τ c)) (hτ : Tendsto τ atTop atTop) (pos : ∀ a, 0 ≤ x a) :
    ∃ N : ℕ, ∀ᶠ c in atTop, ρ c ^ N ≤ x (y c) := by
  have vis' : ∀ᶠ c in atTop, (δ ∘ y) c ^ K ≤ |(x ∘ y) c| := by
    filter_upwards [hτ.eventually vis,onS] with c h₁ h₂
    simp only [Function.comp_apply]
    rw [h₂]
    exact h₁
  obtain ⟨N,hN⟩ := comp.pow_le_of_visible vis' hρ (Eventually.of_forall fun a => hδ (y a))
  refine ⟨N,?_⟩
  filter_upwards [hN] with c hc
  rwa [Function.comp_apply,abs_of_nonneg (pos _)] at hc

/-- Comparability is read on any floor which agrees eventually. -/
theorem ComparableLogs.congr_right {ρ δ δ' : ℕ → ℝ} (h : ComparableLogs ρ δ)
    (same : ∀ᶠ a in atTop, δ' a = δ a) : ComparableLogs ρ δ' := by
  obtain ⟨c,K,hc,hK,ev⟩ := h
  refine ⟨c,K,hc,hK,?_⟩
  filter_upwards [ev,same] with a ha hs
  rw [hs]
  exact ha

#print axioms ComparableLogs.congr_right
#print axioms ComparableLogs.pow_le_of_visible
#print axioms ComparableLogs.lower_of_visible

end Hilbert16.CleanRoom
