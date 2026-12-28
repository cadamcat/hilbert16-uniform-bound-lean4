import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleProfiles
/-! # Actual limiting middle clocks and signed slow amplitudes -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- A fixed multiplicative cut preserves the infinite additive ratio.
The ratio to the old outer action tends to its positive fixed fraction.
Source: 10-terminal.tex:316–330,517–530; 11-counting.tex:724–778. -/
theorem additiveMiddle_clock_limits (q Q δ : ℕ → ℝ) (δ₀ A : ℝ)
    (hA : 0 < A) (hq : ∀ n, 0 < q n) (hQ : ∀ n, 0 < Q n)
    (ratio : Tendsto (fun n => Q n / q n) atTop atTop)
    (inverse : Tendsto (fun n => q n / Q n) atTop (𝓝 0))
    (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n => additiveMiddleOuter A (q n) (Q n) (δ n) /
      additiveMiddleInner A (q n)) atTop atTop ∧
      Tendsto (fun n => additiveMiddleOuter A (q n) (Q n) (δ n) / Q n)
        atTop (𝓝 (1 / A)) := by
  constructor
  · have hd := ((hδ.mul_const (Real.log A)).div_const A).neg
    have hl := (ratio.atTop_div_const (mul_pos hA hA)).atTop_add hd
    apply hl.congr'
    exact Eventually.of_forall fun n => by
      simpa only [sub_eq_add_neg] using
        (additiveMiddleOuter_clockRatio A (q n) (Q n) (δ n) hA.ne' (hq n).ne').symm
  · have hl := (tendsto_const_nhds (x := 1 / A)).sub ((hδ.mul inverse).mul_const (Real.log A))
    simp only [mul_zero, zero_mul, sub_zero] at hl
    apply hl.congr'
    exact Eventually.of_forall fun n =>
      (additiveMiddleOuter_oldRatio A (q n) (Q n) (δ n) hA.ne' (hQ n).ne').symm

/-- The actual reanchored profiles converge to the contracted signed-power
tuple. Positive and negative old powers keep their respective endpoints.
Source: 10-terminal.tex:316–330,890–945; 11-counting.tex:724–778. -/
theorem additiveMiddle_slow_limits (L : SlowProfileList)
    (q Q δ : ℕ → ℝ) (χ : ℕ → Space L.count) (χ₀ : Space L.count) (A : ℝ)
    (hA : 0 < A) (hq : ∀ n, 0 < q n)
    (hχ : Tendsto χ atTop (𝓝 χ₀))
    (houter : Tendsto (fun n => additiveMiddleOuter A (q n) (Q n) (δ n) / Q n)
      atTop (𝓝 (1 / A))) :
    Tendsto (fun n => additiveReanchoredSlow L (q n) (Q n)
      (additiveMiddleInner A (q n)) (additiveMiddleOuter A (q n) (Q n) (δ n)) (χ n))
      atTop (𝓝 (additiveMiddleSlowLimit L A χ₀)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have hχj := tendsto_pi_nhds.mp hχ j
  have he : (L.exponent j : ℝ) ≠ 0 := by exact_mod_cast L.nonzero j
  by_cases hn : L.exponent j < 0
  · have hn' : (L.exponent j : ℝ) < 0 := by exact_mod_cast hn
    have hl := hχj.mul_const (Real.rpow A (L.exponent j : ℝ))
    simpa [additiveReanchoredSlow, additiveMiddleInner, additiveMiddleSlowLimit,
      hn, abs_of_neg hn', mul_div_cancel_right₀ _ (hq _).ne'] using hl
  · have he' : 0 < (L.exponent j : ℝ) :=
      lt_of_le_of_ne (by exact_mod_cast le_of_not_gt hn) (Ne.symm he)
    have hr := (continuousAt_id.rpow_const (p := (L.exponent j : ℝ))
      (x := 1 / A) (Or.inl (one_div_ne_zero hA.ne'))).tendsto.comp houter
    have hl := hχj.mul hr
    simpa only [Function.comp_def, id_eq, additiveReanchoredSlow, if_neg hn, additiveMiddleSlowLimit,
      abs_of_pos he', Real.rpow_eq_pow, one_div, ← Real.rpow_neg_eq_inv_rpow] using hl

end Hilbert16.RawPackets
