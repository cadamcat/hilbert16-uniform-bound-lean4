import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.MixedLayers.Pending.ConeConvolution
/-! # Cone bound of exponential convolutions with split shift bounds -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- **Cone bound with split shift bounds**: the convolution bound of `exists_convolution_cone_bound` when the relative
shifts have imaginary parts small against the clock angle and real parts small in absolute terms.
Source: `08-mixed.tex:217–246,388–420`. -/
theorem exists_convolution_cone_bound_split (a : ℝ) (ha : 0 < a) :
    ∃ K s κ T₁ : ℝ, 1 ≤ K ∧ 0 < s ∧ 0 < κ ∧ ∀ (r : ℕ) (ν : Fin (r + 1) → ℝ) (ε : Fin (r + 1) → ℂ) (L : ℂ),
      (∀ j, 0 ≤ ν j) → (∀ j j' : Fin (r + 1), a * |(j : ℝ) - (j' : ℝ)| ≤ ν j + ν j') →
      (∀ j, |(ε j).im| ≤ κ * (L.re / ‖L‖) ∧ |(ε j).re| ≤ κ) → T₁ ≤ L.re → s * Real.log ‖L‖ < L.re →
      ‖exponentialConvolution (List.ofFn fun j => (ν j : ℂ) * (1 + ε j)) L‖ ≤
        K ^ (r + 1) / (r.factorial : ℝ) := by
  obtain ⟨K, s, κ₀, T₁, hK, hs, hκ₀, hmain⟩ := exists_convolution_cone_bound (a / 2) (half_pos ha)
  have hκpos : 0 < min (κ₀ / 4) (1 / 2) := lt_min (by linarith) (by norm_num)
  refine ⟨K, s, min (κ₀ / 4) (1 / 2), T₁, hK, hs, hκpos, ?_⟩
  intro r ν ε L hν hpair hε hT hsL
  -- the real parts of the perturbations stay in `[-1/2, 1/2]`, so `1 + Re ε j ≥ 1/2`
  have hre : ∀ j, 1 / 2 ≤ 1 + (ε j).re := fun j => by
    have h := (abs_le.mp (le_trans (hε j).2 (min_le_right _ _))).1
    linarith
  -- the cone parameter `Re L / ‖L‖` is nonnegative (it is forced by `|Im ε 0| ≤ κ * (Re L / ‖L‖)`)
  have hρ : 0 ≤ L.re / ‖L‖ := by
    have h0 : 0 ≤ min (κ₀ / 4) (1 / 2) * (L.re / ‖L‖) :=
      le_trans (abs_nonneg _) (hε (0 : Fin (r + 1))).1
    by_contra hneg
    have := mul_neg_of_pos_of_neg hκpos (not_le.mp hneg)
    linarith
  -- the new imaginary-direction perturbation `ε' j = i · Im ε j / (1 + Re ε j)`
  have hsep : ∀ j, ‖(⟨0, (ε j).im / (1 + (ε j).re)⟩ : ℂ)‖ ≤ 2 * |(ε j).im| := by
    intro j
    have h1 : ‖(⟨0, (ε j).im / (1 + (ε j).re)⟩ : ℂ)‖ ≤ |(ε j).im / (1 + (ε j).re)| := by
      have := Complex.norm_le_abs_re_add_abs_im (⟨0, (ε j).im / (1 + (ε j).re)⟩ : ℂ)
      simpa using this
    have h2 : |(ε j).im / (1 + (ε j).re)| ≤ 2 * |(ε j).im| := by
      rw [abs_div, abs_of_pos (by linarith [hre j] : (0 : ℝ) < 1 + (ε j).re),
        div_le_iff₀ (by linarith [hre j])]
      nlinarith [abs_nonneg (ε j).im, hre j]
    exact h1.trans h2
  have hεbound : ∀ j, ‖(⟨0, (ε j).im / (1 + (ε j).re)⟩ : ℂ)‖ ≤ κ₀ * (L.re / ‖L‖) := by
    intro j
    have h1 := (hε j).1
    have h2 : min (κ₀ / 4) (1 / 2) * (L.re / ‖L‖) ≤ κ₀ / 4 * (L.re / ‖L‖) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hρ
    have h3 := hsep j
    have h4 : 0 ≤ κ₀ * (L.re / ‖L‖) := mul_nonneg hκ₀.le hρ
    linarith
  -- the new real scales `ν' j = ν j (1 + Re ε j)` are at least `ν j / 2`
  have hνpos : ∀ j, 0 ≤ ν j * (1 + (ε j).re) := fun j =>
    mul_nonneg (hν j) (by linarith [hre j])
  have hνpair : ∀ j j' : Fin (r + 1),
      a / 2 * |(j : ℝ) - (j' : ℝ)| ≤ ν j * (1 + (ε j).re) + ν j' * (1 + (ε j').re) := by
    intro j j'
    have h1 : ν j * (1 / 2) ≤ ν j * (1 + (ε j).re) :=
      mul_le_mul_of_nonneg_left (by linarith [hre j]) (hν j)
    have h2 : ν j' * (1 / 2) ≤ ν j' * (1 + (ε j').re) :=
      mul_le_mul_of_nonneg_left (by linarith [hre j']) (hν j')
    linarith [hpair j j']
  -- the costs agree: `ν j (1 + ε j) = ν j (1 + Re ε j) · (1 + ε' j)`
  have hlist : (List.ofFn fun j => (ν j : ℂ) * (1 + ε j)) =
      List.ofFn fun j => ((ν j * (1 + (ε j).re) : ℝ) : ℂ) *
        (1 + (⟨0, (ε j).im / (1 + (ε j).re)⟩ : ℂ)) := by
    congr 1
    funext j
    have hpos : (0 : ℝ) < 1 + (ε j).re := by linarith [hre j]
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im]
    · simp [Complex.mul_re, Complex.mul_im]
      field_simp
  have key := hmain r (fun j => ν j * (1 + (ε j).re))
    (fun j => (⟨0, (ε j).im / (1 + (ε j).re)⟩ : ℂ)) L hνpos hνpair hεbound hT hsL
  rw [hlist]
  exact key

end Hilbert16.MixedLayers
