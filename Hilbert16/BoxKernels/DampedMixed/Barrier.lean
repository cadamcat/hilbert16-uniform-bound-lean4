import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
/-!
# Barrier bounds for scalar states

A real state whose velocity is dominated by the derivative of a nonnegative
barrier wherever the state is positive (and symmetrically wherever it is
negative), inside a cap above the barrier, stays below the barrier in
absolute value. This is the form in which a damping term `-W y` with
`W ≥ 0` never increases the displacement bound of the forcing.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Set Filter
open scoped Topology

/-- Two-sided barrier bound. -/
theorem abs_le_of_barrier {y y' Bf Bf' : ℝ → ℝ} {b cap κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ)
    (hy : ∀ t ∈ Icc (0 : ℝ) b, HasDerivAt y (y' t) t)
    (hB : ∀ t, HasDerivAt Bf (Bf' t) t)
    (hBnn : ∀ t ∈ Icc (0 : ℝ) b, 0 ≤ Bf t) (hcap : ∀ t ∈ Icc (0 : ℝ) b, Bf t + κ ≤ cap)
    (h0 : |y 0| ≤ Bf 0)
    (hup : ∀ t ∈ Ico (0 : ℝ) b, 0 < y t → y t < cap → y' t ≤ Bf' t)
    (hdn : ∀ t ∈ Ico (0 : ℝ) b, y t < 0 → -cap < y t → -y' t ≤ Bf' t) :
    ∀ t ∈ Icc (0 : ℝ) b, |y t| ≤ Bf t := by
  have hyc : ContinuousOn y (Icc 0 b) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  -- strict barrier with slack δ
  have key : ∀ δ : ℝ, 0 < δ → δ * (1 + b) < κ → ∀ t ∈ Icc (0 : ℝ) b,
      |y t| ≤ Bf t + δ * (1 + t) := by
    intro δ hδ hδκ
    have hBδ : ∀ t, HasDerivAt (fun t => Bf t + δ * (1 + t)) (Bf' t + δ) t := fun t => by
      have h := ((hasDerivAt_id t).const_add 1).const_mul δ
      have h2 := (hB t).add h
      simp only [mul_one] at h2
      exact h2
    have hsmall : ∀ t ∈ Icc (0 : ℝ) b, Bf t + δ * (1 + t) < cap := by
      intro t ht
      have h1 : δ * (1 + t) ≤ δ * (1 + b) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hδ.le
      linarith [hcap t ht]
    have hpos : ∀ t ∈ Icc (0 : ℝ) b, 0 < Bf t + δ * (1 + t) := by
      intro t ht
      have : 0 < δ * (1 + t) := mul_pos hδ (by linarith [ht.1])
      linarith [hBnn t ht]
    have hupper := image_le_of_deriv_right_lt_deriv_boundary hyc
      (fun t ht => (hy t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by have := hpos 0 ⟨le_rfl, hb⟩; linarith [le_abs_self (y 0), h0]) hBδ
      (fun t ht heq => by
        have htI := Ico_subset_Icc_self ht
        have h1 : 0 < y t := by rw [heq]; exact hpos t htI
        have h2 : y t < cap := by rw [heq]; exact hsmall t htI
        linarith [hup t ht h1 h2])
    have hlower := image_le_of_deriv_right_lt_deriv_boundary (f := fun t => -y t)
      (f' := fun t => -y' t) hyc.neg
      (fun t ht => (hy t (Ico_subset_Icc_self ht)).neg.hasDerivWithinAt)
      (by have := hpos 0 ⟨le_rfl, hb⟩; linarith [neg_abs_le (y 0), h0]) hBδ
      (fun t ht heq => by
        have htI := Ico_subset_Icc_self ht
        have h1 : y t < 0 := by
          have := hpos t htI
          have : -y t = Bf t + δ * (1 + t) := heq
          linarith
        have h2 : -cap < y t := by
          have := hsmall t htI
          have : -y t = Bf t + δ * (1 + t) := heq
          linarith
        linarith [hdn t ht h1 h2])
    intro t ht
    rw [abs_le]
    exact ⟨by linarith [hlower ht], hupper ht⟩
  intro t ht
  by_contra hcon
  push Not at hcon
  set gap := |y t| - Bf t with hgap
  have hgap0 : 0 < gap := by rw [hgap]; linarith
  set δ := min (gap / (2 * (1 + b))) (κ / (2 * (1 + b))) with hδ
  have h1b : 0 < 1 + b := by linarith
  have hδ0 : 0 < δ := lt_min (div_pos hgap0 (by linarith)) (div_pos hκ (by linarith))
  have hδκ : δ * (1 + b) < κ := by
    have : δ ≤ κ / (2 * (1 + b)) := min_le_right _ _
    have h2 : δ * (1 + b) ≤ κ / (2 * (1 + b)) * (1 + b) := mul_le_mul_of_nonneg_right this h1b.le
    have h3 : κ / (2 * (1 + b)) * (1 + b) = κ / 2 := by field_simp
    linarith
  have hk := key δ hδ0 hδκ t ht
  have hδg : δ * (1 + t) ≤ gap / 2 := by
    have : δ ≤ gap / (2 * (1 + b)) := min_le_left _ _
    have h2 : δ * (1 + t) ≤ δ * (1 + b) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hδ0.le
    have h3 : δ * (1 + b) ≤ gap / (2 * (1 + b)) * (1 + b) := mul_le_mul_of_nonneg_right this h1b.le
    have h4 : gap / (2 * (1 + b)) * (1 + b) = gap / 2 := by field_simp
    linarith
  linarith

end Hilbert16.BoxKernels
