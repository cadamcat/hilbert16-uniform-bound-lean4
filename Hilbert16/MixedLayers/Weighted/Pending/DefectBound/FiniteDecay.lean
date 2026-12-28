import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.WeightJets
/-! # A common exponential precision for finitely many jets -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Hilbert16.Blueprint

theorem le_foldr_max {α β : Type*} [LinearOrder β] (s : List α) (f : α → β)
    (b : β) {i : α} (hi : i ∈ s) : f i ≤ s.foldr (fun i b => max (f i) b) b := by
  induction s with
  | nil => simp at hi
  | cons j s ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · exact le_max_left _ _
    · exact (ih hi).trans (le_max_right _ _)

theorem foldr_min_le {α β : Type*} [LinearOrder β] (s : List α) (f : α → β)
    (b : β) {i : α} (hi : i ∈ s) : s.foldr (fun i b => min (f i) b) b ≤ f i := by
  induction s with
  | nil => simp at hi
  | cons j s ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hi)

theorem foldr_max_base {α β : Type*} [LinearOrder β] (s : List α) (f : α → β)
    (b : β) : b ≤ s.foldr (fun i b => max (f i) b) b := by
  induction s with
  | nil => exact le_rfl
  | cons j s ih => exact ih.trans (le_max_right _ _)

theorem foldr_min_pos {α : Type*} (s : List α) (f : α → ℝ) (b : ℝ)
    (hb : 0 < b) (hf : ∀ i ∈ s, 0 < f i) :
    0 < s.foldr (fun i b => min (f i) b) b := by
  induction s with
  | nil => exact hb
  | cons j s ih =>
    exact lt_min (hf j (by simp)) (ih (fun i hi => hf i (by simp [hi])))

/-- Fixed powers of a scale budget and inverse margin share a positive exponential
precision over any finite set of estimates. -/
theorem finite_decay_constants {α : Type*} (s : List α)
    (a K : α → ℝ) (N : α → ℕ) (p : α → ℤ)
    (ha : ∀ i ∈ s, 0 < a i) :
    ∃ (a₀ K₀ : ℝ) (N₀ : ℕ) (p₀ : ℤ), 0 < a₀ ∧ 0 ≤ K₀ ∧
      ∀ i ∈ s, p i ≤ p₀ ∧ ∀ W δ U : ℝ, 1 ≤ W → 0 < δ → δ ≤ 1 → 0 ≤ U →
        K i * δ⁻¹ ^ N i * W ^ N i * Real.exp (-(a i * U)) ≤
          K₀ * δ⁻¹ ^ N₀ * W ^ N₀ * Real.exp (-(a₀ * U)) := by
  let a₀ := s.foldr (fun i b => min (a i) b) 1
  let K₀ := s.foldr (fun i b => max |K i| b) 1
  let N₀ := s.foldr (fun i b => max (N i) b) 0
  let p₀ := s.foldr (fun i b => max (p i) b) 0
  have ha₀ : 0 < a₀ := foldr_min_pos s a 1 one_pos ha
  have hK₀ : 0 ≤ K₀ := zero_le_one.trans (foldr_max_base s (fun i => |K i|) 1)
  refine ⟨a₀, K₀, N₀, p₀, ha₀, hK₀, ?_⟩
  intro i hi
  refine ⟨le_foldr_max s p 0 hi, ?_⟩
  intro W δ U hW hδ hδ1 hU
  have hai : a₀ ≤ a i := foldr_min_le s a 1 hi
  have hKi : K i ≤ K₀ := (le_abs_self _).trans (le_foldr_max s (fun i => |K i|) 1 hi)
  have hNi : N i ≤ N₀ := le_foldr_max s N 0 hi
  have hδinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
  have hδpow := pow_le_pow_right₀ hδinv hNi
  have hWpow := pow_le_pow_right₀ hW hNi
  have he : Real.exp (-(a i * U)) ≤ Real.exp (-(a₀ * U)) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_right hai hU)
  calc
    K i * δ⁻¹ ^ N i * W ^ N i * Real.exp (-(a i * U))
        ≤ K₀ * δ⁻¹ ^ N i * W ^ N i * Real.exp (-(a i * U)) := by
          gcongr
    _ ≤ K₀ * δ⁻¹ ^ N₀ * W ^ N₀ * Real.exp (-(a₀ * U)) := by
      exact mul_le_mul (mul_le_mul
        (mul_le_mul_of_nonneg_left hδpow hK₀) hWpow
        (pow_nonneg (by linarith) _) (by positivity)) he
        (Real.exp_pos _).le (by positivity)

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
