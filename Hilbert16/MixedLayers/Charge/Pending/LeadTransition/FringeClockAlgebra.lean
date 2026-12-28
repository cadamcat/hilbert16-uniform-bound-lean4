import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.RealDetuning
/-! # Affine clock mass at the leading fringe -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

/-- A side reserve for the normalized later coefficient mass controls the real part of an
affine clock, including a bounded ordinary remainder. -/
theorem affine_clock_real_error {m : ℕ} (i : Fin m) (c : Fin m → ℝ)
    (Z : Fin m → ℂ) (o : ℂ) (B W : ℝ)
    (hA : 0 < c i) (hB : 0 ≤ B)
    (hzero : ∀ l, l < i → c l = 0)
    (hlater : ∀ l, i < l → 0 ≤ (Z l).re)
    (hside : W * (∑ l ∈ Finset.univ.filter (i < ·), (Z l).re) ≤ (Z i).re)
    (hweight : 4 * (1 + B) *
      (1 + 2 * ∑ l, |if l = i then 0 else c l / c i|) ≤ W)
    (hord : ‖o‖ ≤ c i * (Z i).re / (8 * (1 + B))) :
    |((∑ l, (c l : ℂ) * Z l) + o).re - c i * (Z i).re| ≤
      c i * (Z i).re / (4 * (1 + B)) := by
  classical
  let mass : ℝ := ∑ l, |if l = i then 0 else c l / c i|
  let later := Finset.univ.filter (i < ·)
  have hmass : 0 ≤ mass := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsum0 : 0 ≤ ∑ l ∈ later, (Z l).re :=
    Finset.sum_nonneg fun l hl => hlater l (Finset.mem_filter.mp hl).2
  have hmass_l : ∀ l, i < l → |c l / c i| ≤ mass := by
    intro l hl
    have hne : l ≠ i := ne_of_gt hl
    simpa only [if_neg hne] using
      (Finset.single_le_sum (f := fun q => |if q = i then 0 else c q / c i|)
        (fun q _ => abs_nonneg _) (Finset.mem_univ l))
  have hsplit : (∑ l, c l * (Z l).re) =
      c i * (Z i).re + ∑ l ∈ later, c l * (Z l).re := by
    have hpartition := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun l => i < l) (f := fun l => c l * (Z l).re)
    have hhead : (∑ l ∈ Finset.univ.filter (fun l => ¬ i < l), c l * (Z l).re) =
        c i * (Z i).re := by
      apply Finset.sum_eq_single i
      · intro l hl hne
        have hle : l ≤ i := le_of_not_gt (Finset.mem_filter.mp hl).2
        rw [hzero l (lt_of_le_of_ne hle hne), zero_mul]
      · intro hi
        exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl _⟩)).elim
    rw [hhead] at hpartition
    simpa only [later, add_comm] using hpartition.symm
  have htail : |∑ l ∈ later, c l * (Z l).re| ≤
      c i * mass * (∑ l ∈ later, (Z l).re) := by
    calc
      |∑ l ∈ later, c l * (Z l).re| ≤ ∑ l ∈ later, |c l * (Z l).re| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ later, (c i * mass) * (Z l).re := by
        apply Finset.sum_le_sum
        intro l hl
        have hil := (Finset.mem_filter.mp hl).2
        rw [abs_mul, abs_of_nonneg (hlater l hil)]
        apply mul_le_mul_of_nonneg_right _ (hlater l hil)
        have heq : |c l| = c i * |c l / c i| := by
          rw [abs_div, abs_of_pos hA]
          field_simp
        rw [heq]
        exact mul_le_mul_of_nonneg_left (hmass_l l hil) hA.le
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hden : 0 < 8 * (1 + B) := by positivity
  have hmassW : 8 * (1 + B) * mass ≤ W := by
    dsimp only [mass] at hweight ⊢
    nlinarith
  have htailpaid : c i * mass * (∑ l ∈ later, (Z l).re) ≤
      c i * (Z i).re / (8 * (1 + B)) := by
    apply (le_div_iff₀ hden).mpr
    have h1 := mul_le_mul_of_nonneg_right hmassW hsum0
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hside) hA.le
    nlinarith
  have hre : (∑ l, (c l : ℂ) * Z l).re = ∑ l, c l * (Z l).re := by
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [Complex.add_re, hre, hsplit]
  have habs := abs_add_le (∑ l ∈ later, c l * (Z l).re) o.re
  have ho : |o.re| ≤ c i * (Z i).re / (8 * (1 + B)) :=
    (Complex.abs_re_le_norm o).trans hord
  have hcancel : c i * (Z i).re + (∑ l ∈ later, c l * (Z l).re) + o.re -
      c i * (Z i).re = (∑ l ∈ later, c l * (Z l).re) + o.re := by ring
  rw [hcancel]
  calc
    |(∑ l ∈ later, c l * (Z l).re) + o.re| ≤
        c i * (Z i).re / (8 * (1 + B)) + c i * (Z i).re / (8 * (1 + B)) := by
      linarith [htail.trans htailpaid]
    _ = _ := by
      field_simp [show (1 + B) ≠ 0 by positivity]
      <;> ring

/-- The affine clock reserve leaves more than half a unit of exponential decay at every
nonnegative budget. -/
theorem leading_energy_of_real_error (A B s L : ℝ) (hA : 0 < A)
    (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hL : |L - A * s| ≤ A * s / (4 * (1 + B))) :
    (B + 1 / 2) * s ≤ ((B + 1) / A - 1 / (8 * A)) * L := by
  have hden : 0 < 4 * (1 + B) := by positivity
  have hlow := (abs_le.mp hL).1
  have hlow' : A * s * (4 * (1 + B) - 1) ≤ L * (4 * (1 + B)) := by
    have h := (le_div_iff₀ hden).mp (show A * s - L ≤ A * s / (4 * (1 + B)) by linarith)
    nlinarith
  have hfac : 0 ≤ B + (7 / 8 : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hlow' hfac
  have hmargin : (B + 1 / 2) * (4 * (1 + B)) ≤
      (B + 7 / 8) * (4 * (1 + B) - 1) := by nlinarith
  have hpaid := mul_le_mul_of_nonneg_left hmargin (mul_nonneg hA.le hs)
  have hAden : 0 < A * (4 * (1 + B)) := mul_pos hA hden
  apply (le_of_mul_le_mul_right ?_ hAden)
  have heq : (((B + 1) / A - 1 / (8 * A)) * L) * (A * (4 * (1 + B))) =
      (B + 7 / 8) * L * (4 * (1 + B)) := by field_simp; ring
  rw [heq]
  nlinarith

end Hilbert16.MixedLayers.ChargeLeadTransition
