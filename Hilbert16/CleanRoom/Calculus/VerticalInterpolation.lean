import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
/-! # Interpolation errors on a line

A function with zeros at `± h` is at most half the bound of its second derivative times `|t - h| |t + h|` at `t`, and a
function with zeros at `-h`, `0` and `h` is at most a sixth of the bound of its third derivative times
`|t| |t - h| |t + h|`. Both follow from the theorem of Rolle applied to the function minus its interpolating
polynomial, which has one more zero at `t`. Only derivatives at the points between the zeros and `t` are used.
Source: `04-calculus.tex:695–786`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open scoped Topology

/-- The theorem of Rolle with the derivative asked only at the points of the interval. -/
theorem exists_deriv_eq_zero_of_at {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (diff : ∀ y ∈ Icc a b, DifferentiableAt ℝ f y) (fa : f a = f b) : ∃ ξ ∈ Ioo a b, deriv f ξ = 0 :=
  exists_deriv_eq_zero hab (fun y hy => (diff y hy).continuousAt.continuousWithinAt) fa

/-- Three ordered zeros give a zero of the second derivative between them. -/
theorem exists_deriv2_eq_zero {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (diff : ∀ y ∈ Icc a c, DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ (deriv f) y)
    (fa : f a = 0) (fb : f b = 0) (fc : f c = 0) : ∃ ξ ∈ Ioo a c, deriv (deriv f) ξ = 0 := by
  obtain ⟨ξ₁, h₁, d₁⟩ := exists_deriv_eq_zero_of_at hab
    (fun y hy => (diff y ⟨hy.1, hy.2.trans hbc.le⟩).1) (fa.trans fb.symm)
  obtain ⟨ξ₂, h₂, d₂⟩ := exists_deriv_eq_zero_of_at hbc
    (fun y hy => (diff y ⟨hab.le.trans hy.1, hy.2⟩).1) (fb.trans fc.symm)
  obtain ⟨ξ, h, d⟩ := exists_deriv_eq_zero_of_at (h₁.2.trans h₂.1)
    (fun y hy => (diff y ⟨h₁.1.le.trans hy.1, hy.2.trans h₂.2.le⟩).2) (d₁.trans d₂.symm)
  exact ⟨ξ, ⟨h₁.1.trans h.1, h.2.trans h₂.2⟩, d⟩

/-- Four ordered zeros give a zero of the third derivative between them. -/
theorem exists_deriv3_eq_zero {f : ℝ → ℝ} {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (diff : ∀ y ∈ Icc a d, DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ (deriv f) y ∧
      DifferentiableAt ℝ (deriv (deriv f)) y)
    (fa : f a = 0) (fb : f b = 0) (fc : f c = 0) (fd : f d = 0) :
    ∃ ξ ∈ Ioo a d, deriv (deriv (deriv f)) ξ = 0 := by
  obtain ⟨ξ₁, h₁, d₁⟩ := exists_deriv_eq_zero_of_at hab
    (fun y hy => (diff y ⟨hy.1, hy.2.trans (hbc.trans hcd).le⟩).1) (fa.trans fb.symm)
  obtain ⟨ξ₂, h₂, d₂⟩ := exists_deriv_eq_zero_of_at hbc
    (fun y hy => (diff y ⟨hab.le.trans hy.1, hy.2.trans hcd.le⟩).1) (fb.trans fc.symm)
  obtain ⟨ξ₃, h₃, d₃⟩ := exists_deriv_eq_zero_of_at hcd
    (fun y hy => (diff y ⟨(hab.trans hbc).le.trans hy.1, hy.2⟩).1) (fc.trans fd.symm)
  obtain ⟨ξ, h, d⟩ := exists_deriv2_eq_zero (f := deriv f) (h₁.2.trans h₂.1) (h₂.2.trans h₃.1)
    (fun y hy => ⟨(diff y ⟨h₁.1.le.trans hy.1, hy.2.trans h₃.2.le⟩).2.1,
      (diff y ⟨h₁.1.le.trans hy.1, hy.2.trans h₃.2.le⟩).2.2⟩) d₁ d₂ d₃
  exact ⟨ξ, ⟨h₁.1.trans h.1, h.2.trans h₃.2⟩, d⟩

/-- A function with zeros at `± h`, twice differentiable on an open set containing the hull of `± h` and `t`, is at
`t` at most half the bound of its second derivative on the hull times `|t - h| |t + h|`. -/
theorem abs_le_of_two_zeros {ρ : ℝ → ℝ} {U : Set ℝ} (opened : IsOpen U) {h t M : ℝ} (h0 : 0 < h)
    (sub : Icc (min t (-h)) (max t h) ⊆ U)
    (diff : ∀ y ∈ U, DifferentiableAt ℝ ρ y ∧ DifferentiableAt ℝ (deriv ρ) y)
    (bound : ∀ y ∈ Icc (min t (-h)) (max t h), |deriv (deriv ρ) y| ≤ M)
    (zm : ρ (-h) = 0) (zp : ρ h = 0) : |ρ t| ≤ M / 2 * |(t - h) * (t + h)| := by
  by_cases P0 : (t - h) * (t + h) = 0
  · have : ρ t = 0 := by
      rcases mul_eq_zero.mp P0 with e | e
      · rw [show t = h by linarith]; exact zp
      · rw [show t = -h by linarith]; exact zm
    rw [this, P0]
    simp
  set c := ρ t / ((t - h) * (t + h)) with hc
  let ψ : ℝ → ℝ := fun y => ρ y - c * ((y - h) * (y + h))
  have hd (y : ℝ) (hy : y ∈ U) : HasDerivAt ψ (deriv ρ y - c * (2 * y)) y := by
    have p := (((hasDerivAt_id' y).sub_const h).mul ((hasDerivAt_id' y).add_const h)).const_mul c
    convert (diff y hy).1.hasDerivAt.sub p using 1
    ring
  have hdd (y : ℝ) (hy : y ∈ U) : deriv ψ =ᶠ[𝓝 y] fun y => deriv ρ y - c * (2 * y) :=
    Filter.eventually_of_mem (opened.mem_nhds hy) fun y' hy' => (hd y' hy').deriv
  have hd2 (y : ℝ) (hy : y ∈ U) : HasDerivAt (deriv ψ) (deriv (deriv ρ) y - c * 2) y := by
    have p := ((hasDerivAt_id' y).const_mul 2).const_mul c
    have q := (diff y hy).2.hasDerivAt.sub p
    refine (q.congr_of_eventuallyEq (hdd y hy)).congr_deriv ?_
    simp
  have diffψ : ∀ y ∈ U, DifferentiableAt ℝ ψ y ∧ DifferentiableAt ℝ (deriv ψ) y :=
    fun y hy => ⟨(hd y hy).differentiableAt, (hd2 y hy).differentiableAt⟩
  have ψm : ψ (-h) = 0 := by simp [ψ, zm]
  have ψp : ψ h = 0 := by simp [ψ, zp]
  have ψt : ψ t = 0 := by
    change ρ t - c * ((t - h) * (t + h)) = 0
    rw [hc, div_mul_cancel₀ _ P0, sub_self]
  have found : ∃ ξ ∈ Icc (min t (-h)) (max t h), deriv (deriv ψ) ξ = 0 := by
    have tm : t ≠ -h := fun e => P0 (by rw [e]; ring)
    have tp : t ≠ h := fun e => P0 (by rw [e]; ring)
    rcases lt_or_gt_of_ne tm with lt₁ | gt₁
    · obtain ⟨ξ, hξ, d⟩ := exists_deriv2_eq_zero lt₁ (by linarith) (fun y hy => diffψ y (sub ⟨by
          rw [min_eq_left (by linarith)]; exact hy.1, hy.2.trans (le_max_right _ _)⟩)) ψt ψm ψp
      exact ⟨ξ, ⟨(min_le_left _ _).trans hξ.1.le, hξ.2.le.trans (le_max_right _ _)⟩, d⟩
    · rcases lt_or_gt_of_ne tp with lt₂ | gt₂
      · obtain ⟨ξ, hξ, d⟩ := exists_deriv2_eq_zero gt₁ lt₂ (fun y hy => diffψ y (sub ⟨(min_le_right _ _).trans hy.1,
            hy.2.trans (le_max_right _ _)⟩)) ψm ψt ψp
        exact ⟨ξ, ⟨(min_le_right _ _).trans hξ.1.le, hξ.2.le.trans (le_max_right _ _)⟩, d⟩
      · obtain ⟨ξ, hξ, d⟩ := exists_deriv2_eq_zero (by linarith) gt₂ (fun y hy => diffψ y (sub ⟨(min_le_right _ _).trans
            hy.1, by rw [max_eq_left gt₂.le]; exact hy.2⟩)) ψm ψp ψt
        exact ⟨ξ, ⟨(min_le_right _ _).trans hξ.1.le, by rw [max_eq_left gt₂.le]; exact hξ.2.le⟩, d⟩
  obtain ⟨ξ, hξ, d⟩ := found
  rw [(hd2 ξ (sub hξ)).deriv] at d
  have value : ρ t = deriv (deriv ρ) ξ / 2 * ((t - h) * (t + h)) := by
    have : c = deriv (deriv ρ) ξ / 2 := by linarith
    rw [← this, hc, div_mul_cancel₀ _ P0]
  rw [value, abs_mul, abs_div, abs_two]
  have := bound ξ hξ
  gcongr

/-- A function with zeros at `-h`, `0` and `h`, three times differentiable on an open set containing the hull of
`± h` and `t`, is at `t` at most a sixth of the bound of its third derivative on the hull times `|t| |t - h| |t + h|`. -/
theorem abs_le_of_three_zeros {φ : ℝ → ℝ} {U : Set ℝ} (opened : IsOpen U) {h t M : ℝ} (h0 : 0 < h)
    (sub : Icc (min t (-h)) (max t h) ⊆ U)
    (diff : ∀ y ∈ U, DifferentiableAt ℝ φ y ∧ DifferentiableAt ℝ (deriv φ) y ∧ DifferentiableAt ℝ (deriv (deriv φ)) y)
    (bound : ∀ y ∈ Icc (min t (-h)) (max t h), |deriv (deriv (deriv φ)) y| ≤ M)
    (zm : φ (-h) = 0) (z0 : φ 0 = 0) (zp : φ h = 0) : |φ t| ≤ M / 6 * |t ^ 3 - h ^ 2 * t| := by
  by_cases P0 : t ^ 3 - h ^ 2 * t = 0
  · have : φ t = 0 := by
      have f : t * ((t - h) * (t + h)) = 0 := by rw [← P0]; ring
      rcases mul_eq_zero.mp f with e | e
      · rw [e]; exact z0
      rcases mul_eq_zero.mp e with e | e
      · rw [show t = h by linarith]; exact zp
      · rw [show t = -h by linarith]; exact zm
    rw [this, P0]
    simp
  set c := φ t / (t ^ 3 - h ^ 2 * t) with hc
  let ψ : ℝ → ℝ := fun y => φ y - c * (y ^ 3 - h ^ 2 * y)
  have hd (y : ℝ) (hy : y ∈ U) : HasDerivAt ψ (deriv φ y - c * (3 * y ^ 2 - h ^ 2)) y := by
    have p := (((hasDerivAt_pow 3 y).sub ((hasDerivAt_id' y).const_mul (h ^ 2)))).const_mul c
    convert (diff y hy).1.hasDerivAt.sub p using 1
    norm_num <;> ring
  have hdd (y : ℝ) (hy : y ∈ U) : deriv ψ =ᶠ[𝓝 y] fun y => deriv φ y - c * (3 * y ^ 2 - h ^ 2) :=
    Filter.eventually_of_mem (opened.mem_nhds hy) fun y' hy' => (hd y' hy').deriv
  have hd2 (y : ℝ) (hy : y ∈ U) : HasDerivAt (deriv ψ) (deriv (deriv φ) y - c * (6 * y)) y := by
    have p := (((hasDerivAt_pow 2 y).const_mul 3).sub_const (h ^ 2)).const_mul c
    have q := (diff y hy).2.1.hasDerivAt.sub p
    refine (q.congr_of_eventuallyEq (hdd y hy)).congr_deriv ?_
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    push_cast
    ring
  have hdd2 (y : ℝ) (hy : y ∈ U) : deriv (deriv ψ) =ᶠ[𝓝 y] fun y => deriv (deriv φ) y - c * (6 * y) :=
    Filter.eventually_of_mem (opened.mem_nhds hy) fun y' hy' => (hd2 y' hy').deriv
  have hd3 (y : ℝ) (hy : y ∈ U) : HasDerivAt (deriv (deriv ψ)) (deriv (deriv (deriv φ)) y - c * 6) y := by
    have p := ((hasDerivAt_id' y).const_mul 6).const_mul c
    have q := (diff y hy).2.2.hasDerivAt.sub p
    refine (q.congr_of_eventuallyEq (hdd2 y hy)).congr_deriv ?_
    simp
  have diffψ : ∀ y ∈ U, DifferentiableAt ℝ ψ y ∧ DifferentiableAt ℝ (deriv ψ) y ∧
      DifferentiableAt ℝ (deriv (deriv ψ)) y :=
    fun y hy => ⟨(hd y hy).differentiableAt, (hd2 y hy).differentiableAt, (hd3 y hy).differentiableAt⟩
  have ψm : ψ (-h) = 0 := by simp only [ψ, zm]; ring
  have ψ0 : ψ 0 = 0 := by simp only [ψ, z0]; ring
  have ψp : ψ h = 0 := by simp only [ψ, zp]; ring
  have ψt : ψ t = 0 := by
    change φ t - c * (t ^ 3 - h ^ 2 * t) = 0
    rw [hc, div_mul_cancel₀ _ P0, sub_self]
  have inU (y : ℝ) (lo : min t (-h) ≤ y) (hi : y ≤ max t h) : y ∈ U := sub ⟨lo, hi⟩
  have found : ∃ ξ ∈ Icc (min t (-h)) (max t h), deriv (deriv (deriv ψ)) ξ = 0 := by
    have tm : t ≠ -h := fun e => P0 (by rw [e]; ring)
    have tp : t ≠ h := fun e => P0 (by rw [e]; ring)
    have t0 : t ≠ 0 := fun e => P0 (by rw [e]; ring)
    rcases lt_or_gt_of_ne tm with lt₁ | gt₁
    · obtain ⟨ξ, hξ, d⟩ := exists_deriv3_eq_zero lt₁ (by linarith) h0 (fun y hy => diffψ y (inU y
          ((min_le_left _ _).trans hy.1) (hy.2.trans (le_max_right _ _)))) ψt ψm ψ0 ψp
      exact ⟨ξ, ⟨(min_le_left _ _).trans hξ.1.le, hξ.2.le.trans (le_max_right _ _)⟩, d⟩
    rcases lt_or_gt_of_ne t0 with lt₂ | gt₂
    · obtain ⟨ξ, hξ, d⟩ := exists_deriv3_eq_zero gt₁ lt₂ h0 (fun y hy => diffψ y (inU y
          ((min_le_right _ _).trans hy.1) (hy.2.trans (le_max_right _ _)))) ψm ψt ψ0 ψp
      exact ⟨ξ, ⟨(min_le_right _ _).trans hξ.1.le, hξ.2.le.trans (le_max_right _ _)⟩, d⟩
    rcases lt_or_gt_of_ne tp with lt₃ | gt₃
    · obtain ⟨ξ, hξ, d⟩ := exists_deriv3_eq_zero (by linarith) gt₂ lt₃ (fun y hy => diffψ y (inU y
          ((min_le_right _ _).trans hy.1) (hy.2.trans (le_max_right _ _)))) ψm ψ0 ψt ψp
      exact ⟨ξ, ⟨(min_le_right _ _).trans hξ.1.le, hξ.2.le.trans (le_max_right _ _)⟩, d⟩
    · obtain ⟨ξ, hξ, d⟩ := exists_deriv3_eq_zero (by linarith) h0 gt₃ (fun y hy => diffψ y (inU y
          ((min_le_right _ _).trans hy.1) (hy.2.trans (le_max_left _ _)))) ψm ψ0 ψp ψt
      exact ⟨ξ, ⟨(min_le_right _ _).trans hξ.1.le, hξ.2.le.trans (le_max_left _ _)⟩, d⟩
  obtain ⟨ξ, hξ, d⟩ := found
  rw [(hd3 ξ (sub hξ)).deriv] at d
  have value : φ t = deriv (deriv (deriv φ)) ξ / 6 * (t ^ 3 - h ^ 2 * t) := by
    have : c = deriv (deriv (deriv φ)) ξ / 6 := by linarith
    rw [← this, hc, div_mul_cancel₀ _ P0]
  rw [value, abs_mul, abs_div, show |(6 : ℝ)| = 6 by norm_num]
  have := bound ξ hξ
  gcongr

#print axioms exists_deriv2_eq_zero
#print axioms exists_deriv3_eq_zero
#print axioms abs_le_of_two_zeros
#print axioms abs_le_of_three_zeros

end Hilbert16.CleanRoom
