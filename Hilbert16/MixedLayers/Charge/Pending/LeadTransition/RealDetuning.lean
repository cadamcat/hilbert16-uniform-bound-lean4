import Hilbert16.MixedLayers.Charge.TransitionDefs
/-!
# Side dominance controls the real detuning
-/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- Later real scales and a bounded ordinary remainder control the real detuning. -/
theorem real_detuning_le {m : ℕ} (i : Fin m) (h : Fin m → ℝ) (Z : Fin m → ℂ)
    (o : ℂ) (A δ W Lr : ℝ) (hA : 0 < A) (hδ : 0 < δ)
    (hzero : ∀ l, l ≤ i → h l = 0)
    (hlater : ∀ l, i < l → 0 ≤ (Z l).re)
    (hside : W * (∑ l ∈ Finset.univ.filter (i < ·), (Z l).re) ≤ (Z i).re)
    (hweight : 4 * (1 + ∑ l, |h l|) / (A * δ) ≤ W)
    (hord : ‖o‖ ≤ (A * δ / 4) * (Z i).re)
    (hL : (A / 2) * (Z i).re ≤ Lr) :
    |((∑ l, (h l : ℂ) * Z l) + o).re| ≤ δ * Lr := by
  classical
  let mass : ℝ := ∑ l, |h l|
  let later : Finset (Fin m) := Finset.univ.filter (i < ·)
  have hmass : 0 ≤ mass := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hmass_l : ∀ l, |h l| ≤ mass := by
    intro l
    change |h l| ≤ ∑ q, |h q|
    exact Finset.single_le_sum (fun q _ => abs_nonneg (h q)) (Finset.mem_univ l)
  have hsplit : (∑ l, h l * (Z l).re) = ∑ l ∈ later, h l * (Z l).re := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro l _ hnot
    have hli : l ≤ i := le_of_not_gt fun hil =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hil⟩)
    rw [hzero l hli, zero_mul]
  have hlater0 : ∀ l ∈ later, 0 ≤ (Z l).re := by
    intro l hl
    exact hlater l (Finset.mem_filter.mp hl).2
  have hsum0 : 0 ≤ ∑ l ∈ later, (Z l).re :=
    Finset.sum_nonneg hlater0
  have habs : |∑ l, h l * (Z l).re| ≤ mass * (∑ l ∈ later, (Z l).re) := by
    rw [hsplit]
    calc
      |∑ l ∈ later, h l * (Z l).re| ≤ ∑ l ∈ later, |h l * (Z l).re| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ later, mass * (Z l).re := by
        apply Finset.sum_le_sum
        intro l hl
        rw [abs_mul, abs_of_nonneg (hlater0 l hl)]
        exact mul_le_mul_of_nonneg_right (hmass_l l) (hlater0 l hl)
      _ = mass * (∑ l ∈ later, (Z l).re) := (Finset.mul_sum _ _ _).symm
  have hweight' : 4 * (1 + mass) ≤ W * (A * δ) :=
    (div_le_iff₀ (mul_pos hA hδ)).mp hweight
  have hmassW : mass ≤ (A * δ / 4) * W := by nlinarith
  have hquarter : 0 ≤ A * δ / 4 := by positivity
  have hsum : mass * (∑ l ∈ later, (Z l).re) ≤ (A * δ / 4) * (Z i).re := by
    calc
      mass * (∑ l ∈ later, (Z l).re) ≤
          ((A * δ / 4) * W) * (∑ l ∈ later, (Z l).re) :=
        mul_le_mul_of_nonneg_right hmassW hsum0
      _ = (A * δ / 4) * (W * (∑ l ∈ later, (Z l).re)) := by ring
      _ ≤ (A * δ / 4) * (Z i).re := mul_le_mul_of_nonneg_left hside hquarter
  have hre : (∑ l, (h l : ℂ) * Z l).re = ∑ l, h l * (Z l).re := by
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [Complex.add_re, hre]
  calc
    |(∑ l, h l * (Z l).re) + o.re| ≤ |∑ l, h l * (Z l).re| + |o.re| := abs_add_le _ _
    _ ≤ (A * δ / 4) * (Z i).re + ‖o‖ :=
      add_le_add (habs.trans hsum) (Complex.abs_re_le_norm o)
    _ ≤ (A * δ / 4) * (Z i).re + (A * δ / 4) * (Z i).re := add_le_add le_rfl hord
    _ = δ * ((A / 2) * (Z i).re) := by ring
    _ ≤ δ * Lr := mul_le_mul_of_nonneg_left hL hδ.le

end Hilbert16.MixedLayers.ChargeLeadTransition
