import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ClockSectorOpen
/-!
# The margin of the comparable domain
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/- Proof outline. Let `A := 1 + c₀ + δ₀`, and take `T₁` above `T₀ + 2`, above `4 (κ₀ + 1)` and above `4 A / δ₀ + 4`.
Let `p` lie in the inner domain (threshold `T₁`, slope `2 κ₀`, ratio radius `δ₀ / 2`) and let `‖p' - p‖ < 1`.
Sector: the real part moves by less than `1`, and `log ‖·‖` grows by at most `1 / Re p` over a unit step, which
keeps `p'` in the outer clock sector. Ratio: `‖p'.2 / p'.1 - p.2 / p.1‖ ≤ A / Re p'`, which is below `δ₀ / 2`.
Detuning: write `p'.2 - c₀ p'.1 = (p.2 - c₀ p.1) + ((p'.2 - p.2) - c₀ (p'.1 - p.1))`. The real part of the first
summand is below `(δ₀ / 2) Re p`, and the second summand has norm below `1 + c₀`, so the real part of the whole
expression is below `δ₀ (Re p' - 1)` once `Re p` is large. -/
set_option maxHeartbeats 1000000 in
/-- Points deep inside the comparable domain have a ball of radius `1` in a larger comparable domain. -/
theorem mixedComparableDomain_margin_split (c₀ : ℝ) (hc₀ : 0 < c₀) {T₀ κ₀ δ₀ : ℝ} (hT₀ : 0 ≤ T₀) (hκ₀ : 0 < κ₀)
    (hδ₀ : 0 < δ₀) :
    ∃ T₁ : ℝ, T₀ ≤ T₁ ∧ ∀ p ∈ mixedComparableDomain c₀ T₁ (2 * κ₀) (δ₀ / 2),
      Metric.ball p 1 ⊆ mixedComparableDomain c₀ T₀ κ₀ δ₀ := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 1 + c₀ + δ₀ := ⟨_, rfl⟩
  have hδne : δ₀ ≠ 0 := hδ₀.ne'
  have hq : 0 ≤ 4 * A / δ₀ := div_nonneg (by linarith) hδ₀.le
  obtain ⟨T₁, hbase, hTκ, hTA⟩ : ∃ T₁ : ℝ, T₀ + 2 ≤ T₁ ∧ 4 * (κ₀ + 1) ≤ T₁ ∧
      4 * A / δ₀ + 4 ≤ T₁ :=
    ⟨T₀ + 2 + 4 * (κ₀ + 1) + (4 * A / δ₀ + 4), by linarith, by linarith, by linarith⟩
  refine ⟨T₁, by linarith, ?_⟩
  intro p hp p' hp'
  change p.1 ∈ clockSector T₁ (2 * κ₀) ∧ ‖p.2 / p.1 - (c₀ : ℂ)‖ < δ₀ / 2 ∧
    |(p.2 - (c₀ : ℂ) * p.1).re| < (δ₀ / 2) * p.1.re at hp
  rcases hp with ⟨⟨hsectorRe, hsectorLog⟩, hratio, hdetune⟩
  have hdist : ‖p' - p‖ < 1 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hp'
  have hLdiff : ‖p'.1 - p.1‖ < 1 := by
    calc
      ‖p'.1 - p.1‖ = ‖(p' - p).1‖ := rfl
      _ ≤ ‖p' - p‖ := norm_fst_le _
      _ < 1 := hdist
  have hWdiff : ‖p'.2 - p.2‖ < 1 := by
    calc
      ‖p'.2 - p.2‖ = ‖(p' - p).2‖ := rfl
      _ ≤ ‖p' - p‖ := norm_snd_le _
      _ < 1 := hdist
  let x : ℝ := p.1.re
  let r : ℝ := ‖p.1‖
  let r' : ℝ := ‖p'.1‖
  have hxT₁ : T₁ < x := hsectorRe
  have hx0 : 0 < x := by linarith
  have hrx : x ≤ r := by
    have h := Complex.abs_re_le_norm p.1
    have h2 : |p.1.re| = p.1.re := abs_of_pos hx0
    show p.1.re ≤ ‖p.1‖
    linarith
  have hrpos : 0 < r := lt_of_lt_of_le hx0 hrx
  have hrne : r ≠ 0 := hrpos.ne'
  have hκx : κ₀ ≤ x / 4 := by
    have h := lt_of_le_of_lt hTκ hxT₁
    linarith
  have hκr : κ₀ / r ≤ 1 / 4 := by
    rw [div_le_iff₀ hrpos]
    linarith
  have hx4 : 4 < x := by
    have h := lt_of_le_of_lt hTκ hxT₁
    linarith
  have hxMinusPos : 0 < x - 1 := by linarith
  have hreErr : |p'.1.re - p.1.re| ≤ ‖p'.1 - p.1‖ := by
    have h := Complex.abs_re_le_norm (p'.1 - p.1)
    simpa only [Complex.sub_re] using h
  have hRe' : x - 1 < p'.1.re := by
    have hlow : -(‖p'.1 - p.1‖) ≤ p'.1.re - x := (abs_le.mp hreErr).1
    linarith
  have hRe'pos : 0 < p'.1.re := by linarith
  have hr'pos : 0 < r' := by
    have h := Complex.abs_re_le_norm p'.1
    have h2 : |p'.1.re| = p'.1.re := abs_of_pos hRe'pos
    show 0 < ‖p'.1‖
    linarith
  have hp'0 : p'.1 ≠ 0 := norm_pos_iff.mp hr'pos
  have hp0 : p.1 ≠ 0 := norm_pos_iff.mp hrpos
  have hr'le : r' ≤ r + 1 := by
    have htri : ‖(p'.1 - p.1) + p.1‖ ≤ ‖p'.1 - p.1‖ + ‖p.1‖ := norm_add_le _ _
    rw [sub_add_cancel] at htri
    show ‖p'.1‖ ≤ ‖p.1‖ + 1
    linarith
  have hratioNorm : r' / r ≤ 1 + 1 / r := by
    rw [div_le_iff₀ hrpos]
    have e : (1 + 1 / r) * r = r + 1 := by field_simp
    linarith
  have hlogratio : Real.log (r' / r) ≤ r' / r - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hr'pos hrpos)
  have hlogGrowth : Real.log r' ≤ Real.log r + 1 / r := by
    have h := Real.log_div hr'pos.ne' hrpos.ne'
    rw [h] at hlogratio
    linarith [hratioNorm]
  have hκlog : κ₀ * Real.log r' ≤ κ₀ * Real.log r + κ₀ / r := by
    calc
      κ₀ * Real.log r' ≤ κ₀ * (Real.log r + 1 / r) :=
        mul_le_mul_of_nonneg_left hlogGrowth hκ₀.le
      _ = κ₀ * Real.log r + κ₀ / r := by ring
  have hsectorLog' : 2 * κ₀ * Real.log r < x := hsectorLog
  have hκlogOld : κ₀ * Real.log r < x / 2 := by linarith
  have hκlogNew : κ₀ * Real.log r' < x - 1 := by
    have hsmall : κ₀ * Real.log r + κ₀ / r < x - 1 := by linarith
    exact lt_of_le_of_lt hκlog hsmall
  have hReRoom : T₀ < p'.1.re := by linarith
  have hsector' : p'.1 ∈ clockSector T₀ κ₀ := by
    show T₀ < p'.1.re ∧ κ₀ * Real.log ‖p'.1‖ < p'.1.re
    exact ⟨hReRoom, lt_trans hκlogNew hRe'⟩
  have hbig : 4 * A + 4 * δ₀ < δ₀ * x := by
    have hTlarge : 4 * A / δ₀ + 4 < x := lt_of_le_of_lt hTA hxT₁
    have hmul := mul_lt_mul_of_pos_left hTlarge hδ₀
    have hid : δ₀ * (4 * A / δ₀) = 4 * A := by field_simp
    linarith
  have hdetunePerturb : |(p'.2 - (c₀ : ℂ) * p'.1).re| < δ₀ * (x - 1) := by
    have hdiff : p'.2 - (c₀ : ℂ) * p'.1 =
        (p.2 - (c₀ : ℂ) * p.1) + ((p'.2 - p.2) - (c₀ : ℂ) * (p'.1 - p.1)) := by
      ring
    have hnormC : ‖(c₀ : ℂ)‖ = c₀ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₀]
    have hbNorm : ‖(p'.2 - p.2) - (c₀ : ℂ) * (p'.1 - p.1)‖ < 1 + c₀ := by
      calc
        ‖(p'.2 - p.2) - (c₀ : ℂ) * (p'.1 - p.1)‖
            ≤ ‖p'.2 - p.2‖ + ‖(c₀ : ℂ) * (p'.1 - p.1)‖ := norm_sub_le _ _
        _ = ‖p'.2 - p.2‖ + c₀ * ‖p'.1 - p.1‖ := by rw [norm_mul, hnormC]
        _ < 1 + c₀ := by
          have hcsmall := mul_lt_mul_of_pos_left hLdiff hc₀
          linarith [hWdiff]
    have hdetuneOld : |(p.2 - (c₀ : ℂ) * p.1).re| < (δ₀ / 2) * x := hdetune
    calc
      |(p'.2 - (c₀ : ℂ) * p'.1).re|
          = |(p.2 - (c₀ : ℂ) * p.1).re + ((p'.2 - p.2) - (c₀ : ℂ) * (p'.1 - p.1)).re| := by
            rw [hdiff, Complex.add_re]
      _ ≤ |(p.2 - (c₀ : ℂ) * p.1).re| + |((p'.2 - p.2) - (c₀ : ℂ) * (p'.1 - p.1)).re| :=
            abs_add_le _ _
      _ ≤ |(p.2 - (c₀ : ℂ) * p.1).re| + ‖(p'.2 - p.2) - (c₀ : ℂ) * (p'.1 - p.1)‖ := by
            linarith [Complex.abs_re_le_norm ((p'.2 - p.2) - (c₀ : ℂ) * (p'.1 - p.1))]
      _ < (δ₀ / 2) * x + (1 + c₀) := add_lt_add hdetuneOld hbNorm
      _ < δ₀ * (x - 1) := by linarith [hbig, hA, hc₀, hδ₀]
  have hdetune' : |(p'.2 - (c₀ : ℂ) * p'.1).re| < δ₀ * p'.1.re :=
    lt_of_lt_of_le hdetunePerturb (mul_le_mul_of_nonneg_left hRe'.le hδ₀.le)
  have hcNorm : ‖(c₀ : ℂ)‖ = c₀ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₀]
  have hratioBound : ‖p.2 / p.1‖ ≤ c₀ + δ₀ / 2 := by
    have hstrict : ‖p.2 / p.1‖ < δ₀ / 2 + c₀ := by
      calc
        ‖p.2 / p.1‖ = ‖(p.2 / p.1 - (c₀ : ℂ)) + (c₀ : ℂ)‖ := by congr 1; ring
        _ ≤ ‖p.2 / p.1 - (c₀ : ℂ)‖ + ‖(c₀ : ℂ)‖ := norm_add_le _ _
        _ < δ₀ / 2 + c₀ := by rw [hcNorm]; linarith [hratio]
    linarith
  have hratioPerturb : ‖p'.2 / p'.1 - p.2 / p.1‖ ≤ A / r' := by
    have hident : p'.2 / p'.1 - p.2 / p.1 =
        ((p'.2 - p.2) + (p.2 / p.1) * (p.1 - p'.1)) / p'.1 := by
      field_simp [hp0, hp'0]
      ring
    have hLdiffRev : ‖p.1 - p'.1‖ ≤ 1 := by
      rw [norm_sub_rev]
      exact hLdiff.le
    have hnum : ‖(p'.2 - p.2) + (p.2 / p.1) * (p.1 - p'.1)‖ ≤ A := by
      calc
        _ ≤ ‖p'.2 - p.2‖ + ‖(p.2 / p.1) * (p.1 - p'.1)‖ := norm_add_le _ _
        _ = ‖p'.2 - p.2‖ + ‖p.2 / p.1‖ * ‖p.1 - p'.1‖ := by rw [norm_mul]
        _ ≤ 1 + (c₀ + δ₀ / 2) * 1 :=
          add_le_add hWdiff.le (mul_le_mul hratioBound hLdiffRev (norm_nonneg _) (by linarith))
        _ ≤ A := by linarith
    calc
      ‖p'.2 / p'.1 - p.2 / p.1‖
          = ‖(p'.2 - p.2) + (p.2 / p.1) * (p.1 - p'.1)‖ / ‖p'.1‖ := by
            rw [hident, norm_div]
      _ ≤ A / ‖p'.1‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
      _ = A / r' := rfl
  have hratioDen : A < (δ₀ / 2) * r' := by
    have hr'lower : x - 1 < r' := by
      show x - 1 < ‖p'.1‖
      have h := Complex.abs_re_le_norm p'.1
      have h2 : |p'.1.re| = p'.1.re := abs_of_pos hRe'pos
      linarith
    have hm := mul_lt_mul_of_pos_left hr'lower (half_pos hδ₀)
    linarith
  have hratioSmall : A / r' < δ₀ / 2 := (div_lt_iff₀ hr'pos).2 hratioDen
  have hratio' : ‖p'.2 / p'.1 - (c₀ : ℂ)‖ < δ₀ := by
    have hsum : p'.2 / p'.1 - (c₀ : ℂ) =
        (p'.2 / p'.1 - p.2 / p.1) + (p.2 / p.1 - (c₀ : ℂ)) := by ring
    rw [hsum]
    have hperturbSmall : ‖p'.2 / p'.1 - p.2 / p.1‖ < δ₀ / 2 :=
      lt_of_le_of_lt hratioPerturb hratioSmall
    calc
      ‖(p'.2 / p'.1 - p.2 / p.1) + (p.2 / p.1 - (c₀ : ℂ))‖
          ≤ ‖p'.2 / p'.1 - p.2 / p.1‖ + ‖p.2 / p.1 - (c₀ : ℂ)‖ := norm_add_le _ _
      _ < δ₀ / 2 + δ₀ / 2 := add_lt_add hperturbSmall hratio
      _ = δ₀ := by ring
  change p'.1 ∈ clockSector T₀ κ₀ ∧ ‖p'.2 / p'.1 - (c₀ : ℂ)‖ < δ₀ ∧
    |(p'.2 - (c₀ : ℂ) * p'.1).re| < δ₀ * p'.1.re
  exact ⟨hsector', hratio', hdetune'⟩

end Hilbert16.MixedLayers
