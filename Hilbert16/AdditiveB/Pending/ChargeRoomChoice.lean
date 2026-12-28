import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveB.ChargeDescription
/-! # The clock rooms of the residual charge data -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint
open Hilbert16.AdditiveA (additiveAClockRoom)

private lemma mul_log_lt_three_quarters {s Q : ℝ} (hs : 0 < s) (hQ : (8 * s + 8) ^ 2 < Q) :
    s * Real.log Q < 3 * Q / 4 := by
  have hs8 : 0 ≤ 8 * s + 8 := by linarith
  have hQpos : 0 < Q := lt_of_le_of_lt (sq_nonneg _) hQ
  have hroot : 8 * s + 8 < Real.sqrt Q := by
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hQ
    rwa [Real.sqrt_sq hs8] at h1
  have hlog : Real.log Q ≤ 2 * Real.sqrt Q - 2 := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hQpos)
    rw [Real.log_sqrt hQpos.le] at h
    linarith
  have hkey : 2 * s ≤ 3 / 4 * Real.sqrt Q := by
    have h1 : (3 / 4 : ℝ) * (8 * s + 8) = 6 * s + 6 := by ring
    have h2 : (3 / 4 : ℝ) * (8 * s + 8) < 3 / 4 * Real.sqrt Q :=
      mul_lt_mul_of_pos_left hroot (by norm_num)
    linarith
  have hterm : 2 * s * Real.sqrt Q ≤ 3 * Q / 4 := by
    have hsq : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt hQpos.le
    calc 2 * s * Real.sqrt Q
      _ ≤ (3 / 4 * Real.sqrt Q) * Real.sqrt Q :=
        mul_le_mul_of_nonneg_right hkey (Real.sqrt_nonneg Q)
      _ = 3 / 4 * (Real.sqrt Q * Real.sqrt Q) := by ring
      _ = 3 * Q / 4 := by rw [hsq]; ring
  calc s * Real.log Q
    _ < s * (2 * Real.sqrt Q) := by
      refine mul_lt_mul_of_pos_left (lt_of_le_of_lt hlog ?_) hs
      linarith
    _ = 2 * s * Real.sqrt Q := by ring
    _ ≤ 3 * Q / 4 := hterm

private lemma clockRoom_subset {θ₀ s₀ α₀ θ₁ s₁ α₁ : ℝ} (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ + 2 ≤ θ₁)
    (hs₁ : 0 ≤ s₁) (hs₀ : s₀ ≤ s₁) (hα₁ : 0 < α₁) (h2α₀ : 2 * α₁ ≤ α₀) (upper : Bool) :
    additiveAClockRoom θ₁ s₁ α₁ upper ⊆ additiveAClockRoom θ₀ s₀ α₀ upper := by
  intro p hp
  simp only [additiveAClockRoom, Set.mem_ofPred_eq] at hp ⊢
  obtain ⟨hθq, hqQ, hgap, hsecq, hsecQ⟩ := hp
  have hqre : 0 < p.1.re := by linarith
  have hqre_norm : p.1.re ≤ ‖p.1‖ := by
    have h := Complex.abs_re_le_norm p.1
    rwa [abs_of_pos hqre] at h
  have hQnorm1 : (1 : ℝ) < ‖p.2‖ := by linarith
  have hlogQ : 0 ≤ Real.log ‖p.2‖ := Real.log_nonneg (le_of_lt hQnorm1)
  have hQre : 0 < p.2.re := by
    have hre : (p.2 - p.1).re = p.2.re - p.1.re := Complex.sub_re p.2 p.1
    have hnonneg : 0 ≤ s₁ * Real.log ‖p.2‖ := mul_nonneg hs₁ hlogQ
    have h1 : p.2.re = (p.2 - p.1).re + p.1.re := by rw [hre]; ring
    linarith
  refine ⟨by linarith, hqQ, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs₀ hlogQ) hgap
  · have h1 : -(α₀ * p.1.re) < -(α₁ * p.1.re) := by
      have h := mul_lt_mul_of_pos_left (by linarith : α₁ < α₀) hqre
      linarith
    exact lt_trans h1 hsecq
  · have h1 : -(α₀ * p.2.re) < -(α₁ * p.2.re) := by
      have h := mul_lt_mul_of_pos_left (by linarith : α₁ < α₀) hQre
      linarith
    exact lt_trans h1 hsecQ

/- Proof sketch. `α₁ := min α₀ α / 2`, `θ₁ := max (θ₀ + 2) (max (θ + 1) (1 / α₁))`,
`s₁ := max s₀ s + 1`; `T₀ := (8 s₁ + 8) ^ 2`, from `Real.log Q ≤ 2 (√Q - 1)` (`Real.log_sqrt`,
`Real.log_le_sub_one_of_pos` on `√Q`) and `√Q > 8 s₁ + 8`. Monotonicity of the clock room:
`θ₀ < θ₁`; `4 ‖q‖ < ‖Q‖` with `θ₁ < q.re ≤ ‖q‖` and `θ₁ > 2` gives `1 < ‖Q‖`, so `0 ≤ log ‖Q‖`
and `s₀ log ‖Q‖ ≤ s₁ log ‖Q‖`; `Q.re > q.re` from the slope condition, and `α₁ ≤ α₀` with
`0 < re` for both clocks give the angle conditions. -/
/-- Clock rooms of the charge data inside given ones with unit margins, inside the record's angle
and threshold, and with slope below the real clock gap beyond some value.
Source: `06-additive.tex:129–163`. -/
theorem additiveB_chargeRoom_choice {θ₀ s₀ α₀ θ s α : ℝ} (hθ₀ : 0 < θ₀) (hα₀ : 0 < α₀)
    (hα : 0 < α) :
    ∃ θ₁ s₁ α₁ T₀ : ℝ, θ₀ + 2 ≤ θ₁ ∧ θ + 1 ≤ θ₁ ∧ s₀ + 1 ≤ s₁ ∧ s + 1 ≤ s₁ ∧ 0 < α₁ ∧
      2 * α₁ ≤ α₀ ∧ 2 * α₁ ≤ α ∧ 1 ≤ α₁ * θ₁ ∧ 0 ≤ T₀ ∧
      (∀ Q : ℝ, T₀ < Q → s₁ * Real.log Q < 3 * Q / 4) ∧
      ∀ upper : Bool, additiveAClockRoom θ₁ s₁ α₁ upper ⊆ additiveAClockRoom θ₀ s₀ α₀ upper := by
  have hα₁pos : 0 < min α₀ α / 2 := by positivity
  have htwice : 2 * (min α₀ α / 2) = min α₀ α := by
    rw [mul_comm, div_mul_cancel₀ _ (by norm_num)]
  have h2α₀ : 2 * (min α₀ α / 2) ≤ α₀ := by rw [htwice]; exact min_le_left _ _
  have h2α : 2 * (min α₀ α / 2) ≤ α := by rw [htwice]; exact min_le_right _ _
  have hα₁θ₁ : 1 ≤ min α₀ α / 2 * max (θ₀ + 2) (max (θ + 1) (1 / (min α₀ α / 2))) := by
    have h1 : min α₀ α / 2 * (1 / (min α₀ α / 2)) = 1 := mul_one_div_cancel (ne_of_gt hα₁pos)
    have h2 : 1 / (min α₀ α / 2) ≤ max (θ₀ + 2) (max (θ + 1) (1 / (min α₀ α / 2))) :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h3 := mul_le_mul_of_nonneg_left h2 hα₁pos.le
    rwa [h1] at h3
  refine ⟨max (θ₀ + 2) (max (θ + 1) (1 / (min α₀ α / 2))), max 1 (max s₀ s + 1), min α₀ α / 2,
    (8 * max 1 (max s₀ s + 1) + 8) ^ 2, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (by linarith [le_max_left s₀ s, le_max_right 1 (max s₀ s + 1)] :
      s₀ + 1 ≤ max 1 (max s₀ s + 1)),
    (by linarith [le_max_right s₀ s, le_max_right 1 (max s₀ s + 1)] :
      s + 1 ≤ max 1 (max s₀ s + 1)), hα₁pos, h2α₀, h2α,
    hα₁θ₁, sq_nonneg _, ?_, ?_⟩
  · intro Q hQ
    exact mul_log_lt_three_quarters (by positivity) hQ
  · intro upper
    exact clockRoom_subset hθ₀ (le_max_left _ _)
      (by positivity) (by linarith [le_max_left s₀ s, le_max_right 1 (max s₀ s + 1)])
      hα₁pos h2α₀ upper

end Hilbert16.AdditiveB
