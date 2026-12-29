import Hilbert16.OneRateLayers.ChartRoomGeometry
/-! # The inverse-index endpoint of a leading-modulus comparison -/

noncomputable section

namespace Hilbert16.OneRateLayers.PrefixLeadModulus

open Set Filter Hilbert16.Blueprint

/-- Side dominance leaves a positive fraction of a row's first real term.
The weight includes every absolute coefficient, so the remaining fraction
does not require doubling the side weight. -/
theorem row_lower_of_ratio {m : ℕ} (c : Space m) (s : Fin m)
    (ha : 0 < c s) (hzero : ∀ l, l < s → c l = 0) (Z : Fin m → ℂ)
    (hpos : ∀ l, s ≤ l → 0 ≤ (Z l).re)
    (hratio : ∀ l, s < l →
      (1 + (∑ t, |c t|) / c s) * (Z l).re ≤ (Z s).re) :
    c s / (1 + (∑ t, |c t|) / c s) * (Z s).re ≤
      (∑ l, (c l : ℂ) * Z l).re := by
  classical
  let S := ∑ t, |c t|
  let W := 1 + S / c s
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hW : 0 < W := by dsimp [W]; positivity
  have hWs : W * c s = c s + S := by dsimp [W]; field_simp
  have hx := hpos s le_rfl
  have hterm : ∀ l ∈ Finset.univ.erase s,
      -|c l| * (Z s).re ≤ W * (c l * (Z l).re) := by
    intro l hl
    have hne : l ≠ s := Finset.ne_of_mem_erase hl
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hzero l hlt]
    · have hy := hpos l hgt.le
      have h1 : -(|c l| * (Z l).re) ≤ c l * (Z l).re := by
        have h2 := neg_abs_le (c l * (Z l).re)
        simpa [abs_mul, abs_of_nonneg hy] using h2
      have h2 := mul_le_mul_of_nonneg_left h1 hW.le
      have h3 := mul_le_mul_of_nonneg_left (hratio l hgt) (abs_nonneg (c l))
      change -|c l| * (Z s).re ≤ W * (c l * (Z l).re)
      dsimp only [W, S] at h2 ⊢
      nlinarith
  have hsum := Finset.sum_le_sum hterm
  have htail : ∑ l ∈ Finset.univ.erase s, |c l| ≤ S := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun _ _ _ => abs_nonneg _)
  have hlower : -S * (Z s).re ≤
      W * ∑ l ∈ Finset.univ.erase s, c l * (Z l).re := by
    calc -S * (Z s).re ≤ -(∑ l ∈ Finset.univ.erase s, |c l|) * (Z s).re := by
          nlinarith
      _ = ∑ l ∈ Finset.univ.erase s, -|c l| * (Z s).re := by
          simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
      _ ≤ ∑ l ∈ Finset.univ.erase s, W * (c l * (Z l).re) := hsum
      _ = W * ∑ l ∈ Finset.univ.erase s, c l * (Z l).re := by rw [Finset.mul_sum]
  have hre : (∑ l, (c l : ℂ) * Z l).re =
      c s * (Z s).re + ∑ l ∈ Finset.univ.erase s, c l * (Z l).re := by
    rw [Complex.re_sum]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ s)).symm
  rw [hre]
  change c s / W * (Z s).re ≤ _
  rw [div_mul_eq_mul_div, div_le_iff₀ hW]
  have hWsx := congrArg (fun y : ℝ => y * (Z s).re) hWs
  nlinarith

theorem exp_div_one_add_pow_large (p : ℕ) (M : ℝ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      M ≤ Real.exp L / (1 + L) ^ p := by
  obtain ⟨U, hU⟩ := eventually_atTop.1
    ((tendsto_atTop.1 (Real.tendsto_exp_div_pow_atTop p)) (M * Real.exp 1))
  refine ⟨max 1 (U - 1), le_max_left _ _, ?_⟩
  intro L hL
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have h1 := hU (1 + L) (by have := (le_max_right 1 (U - 1)).trans hL; linarith)
  rw [Real.exp_add] at h1
  have hd : 0 < (1 + L) ^ p := by positivity
  have h2 := (le_div_iff₀ hd).mp h1
  apply (le_div_iff₀ hd).mpr
  nlinarith [Real.exp_pos (1 : ℝ)]

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {R : PacketRequest m n k b} {ι : Type}

end Hilbert16.OneRateLayers.PrefixLeadModulus
