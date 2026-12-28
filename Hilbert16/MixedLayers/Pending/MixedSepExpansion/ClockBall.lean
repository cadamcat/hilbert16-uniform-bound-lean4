import Hilbert16.MixedLayers.Pending.MixedSepExpansion.HighNormalDomain
/-! # Fixed clock balls inside the open separated estimate domain -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set

theorem detuning_sub_norm_le (c₀ : ℝ) (p p' : ℂ × ℂ) :
    ‖(p'.2 - (c₀ : ℂ) * p'.1) - (p.2 - (c₀ : ℂ) * p.1)‖ ≤
      (1 + |c₀|) * ‖p' - p‖ := by
  have heq : (p'.2 - (c₀ : ℂ) * p'.1) - (p.2 - (c₀ : ℂ) * p.1) =
      (p' - p).2 - (c₀ : ℂ) * (p' - p).1 := by simp; ring
  rw [heq]
  calc
    _ ≤ ‖(p' - p).2‖ + ‖(c₀ : ℂ) * (p' - p).1‖ := norm_sub_le _ _
    _ = ‖(p' - p).2‖ + |c₀| * ‖(p' - p).1‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖p' - p‖ + |c₀| * ‖p' - p‖ :=
      add_le_add (norm_snd_le _) (mul_le_mul_of_nonneg_left (norm_fst_le _) (abs_nonneg _))
    _ = _ := by ring

theorem exists_clock_ball_domain (c₀ A δ : ℝ) (hδ : 0 < δ) (σ : ℕ) :
    ∃ L₀ δ₁ : ℝ, 0 < δ₁ ∧ ∀ p : ℂ × ℂ,
      L₀ ≤ p.1.re → ‖p.1‖ ≤ p.1.re ^ σ →
      ‖p.2 - (c₀ : ℂ) * p.1‖ ≤ δ₁ * ‖p.1‖ →
      |(p.2 - (c₀ : ℂ) * p.1).re| ≤ δ₁ * p.1.re →
      Metric.ball p 1 ⊆ highNormalClockDomain c₀ A δ (σ + 1) := by
  let B := 1 + |c₀|
  have hB : 0 < B := by dsimp [B]; positivity
  let L₀ := max (A + 2) (max (4 * (B + δ) / δ + 2) ((2 : ℝ) ^ σ + 3))
  refine ⟨L₀, δ / 4, by positivity, ?_⟩
  intro p hL hσ hH hHre p' hp'
  have hd : ‖p' - p‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hp'
  have hdiff : ‖p'.1 - p.1‖ < 1 := (norm_fst_le (p' - p)).trans_lt hd
  have hre : |p'.1.re - p.1.re| < 1 := by
    have hh := Complex.abs_re_le_norm (p'.1 - p.1)
    simp only [Complex.sub_re] at hh
    exact hh.trans_lt hdiff
  have hreal : p.1.re - 1 < p'.1.re := by linarith [(abs_lt.mp hre).1]
  have hA : A < p'.1.re := by
    have := (le_max_left (A + 2) _).trans hL
    linarith
  have hcentral : (2 : ℝ) ^ σ + 3 ≤ p.1.re :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hlarge : (2 : ℝ) ^ σ + 2 < p'.1.re := by linarith
  have hpow0 : (0 : ℝ) < 2 ^ σ := by positivity
  have hp'1 : 1 ≤ p'.1.re := by linarith
  have hppos : 0 < p'.1.re := by linarith
  have hpnorm : ‖p.1‖ ≤ ‖p'.1‖ + 1 := by
    calc
      _ ≤ ‖p'.1‖ + ‖p.1 - p'.1‖ := norm_le_insert' p.1 p'.1
      _ ≤ ‖p'.1‖ + 1 := by rw [norm_sub_rev]; linarith
  have hp'norm : ‖p'.1‖ ≤ ‖p.1‖ + 1 := by
    calc
      _ ≤ ‖p.1‖ + ‖p'.1 - p.1‖ := norm_le_insert' p'.1 p.1
      _ ≤ ‖p.1‖ + 1 := by linarith
  have hpoly : ‖p'.1‖ < p'.1.re ^ (σ + 1) := by
    have hple : p.1.re ≤ 2 * p'.1.re := by linarith
    have hpown : 1 ≤ p'.1.re ^ σ := one_le_pow₀ hp'1
    calc
      _ ≤ p.1.re ^ σ + 1 := by linarith
      _ ≤ (2 * p'.1.re) ^ σ + 1 :=
        by linarith [pow_le_pow_left₀ (show 0 ≤ p.1.re by linarith) hple σ]
      _ = (2 : ℝ) ^ σ * p'.1.re ^ σ + 1 := by rw [mul_pow]
      _ ≤ ((2 : ℝ) ^ σ + 1) * p'.1.re ^ σ := by nlinarith
      _ < p'.1.re * p'.1.re ^ σ :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have hscale : 4 * (B + δ) < δ * p'.1.re := by
    have hL' : 4 * (B + δ) / δ + 2 ≤ p.1.re :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hL
    have : 4 * (B + δ) / δ < p'.1.re := by linarith
    simpa only [mul_comm] using (div_lt_iff₀ hδ).mp this
  have hHd : ‖(p'.2 - (c₀ : ℂ) * p'.1) - (p.2 - (c₀ : ℂ) * p.1)‖ < B :=
    (detuning_sub_norm_le c₀ p p').trans_lt (by nlinarith)
  have hH' : ‖p'.2 - (c₀ : ℂ) * p'.1‖ < δ * ‖p'.1‖ := by
    have htriangle := norm_le_insert' (p'.2 - (c₀ : ℂ) * p'.1) (p.2 - (c₀ : ℂ) * p.1)
    have hnormre := Complex.re_le_norm p'.1
    nlinarith
  have hHre' : |(p'.2 - (c₀ : ℂ) * p'.1).re| < δ * p'.1.re := by
    have hrealHd : |(p'.2 - (c₀ : ℂ) * p'.1).re - (p.2 - (c₀ : ℂ) * p.1).re| < B := by
      have hh := Complex.abs_re_le_norm
        ((p'.2 - (c₀ : ℂ) * p'.1) - (p.2 - (c₀ : ℂ) * p.1))
      simp only [Complex.sub_re] at hh
      exact hh.trans_lt hHd
    have htri : |(p'.2 - (c₀ : ℂ) * p'.1).re| ≤ |(p.2 - (c₀ : ℂ) * p.1).re| +
        |(p'.2 - (c₀ : ℂ) * p'.1).re - (p.2 - (c₀ : ℂ) * p.1).re| := by
      simpa only [Real.norm_eq_abs] using norm_le_insert'
        (p'.2 - (c₀ : ℂ) * p'.1).re (p.2 - (c₀ : ℂ) * p.1).re
    nlinarith
  exact ⟨hA, hpoly, hH', hHre'⟩

end Hilbert16.MixedLayers.MixedSepExpansion
