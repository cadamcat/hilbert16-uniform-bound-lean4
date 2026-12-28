import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
/-! # Integrated forcing bounds from displacement in a nozero state bin -/

noncomputable section

namespace Hilbert16.TerminalModels

open Set MeasureTheory

/-- A passage of a scalar field of fixed sign in a bin of width `h` bounds
the integral of its nonnegative clock prefactor. The sign is retained
explicitly, so the estimate applies to either physical orientation.
Source: 10-terminal.tex:149–158. -/
theorem nozero_integrated_displacement
    (z weight factor : ℝ → ℝ) (a b m h σ : ℝ) (hab : a ≤ b) (hm : 0 < m)
    (hσ : |σ| = 1)
    (hw : ContinuousOn weight (Icc a b)) (hf : ContinuousOn factor (Icc a b))
    (hwpos : ∀ t ∈ Icc a b, 0 ≤ weight t)
    (hfactor : ∀ t ∈ Icc a b, m ≤ σ * factor t)
    (hsolution : ∀ t ∈ Icc a b, HasDerivAt z (weight t * factor t) t)
    (hbin : |z b - z a| ≤ h) :
    (∫ t in a..b, weight t) ≤ h / m := by
  have hiw : IntervalIntegrable weight volume a b :=
    hw.intervalIntegrable_of_Icc hab
  have hip : IntervalIntegrable (fun t => weight t * factor t) volume a b :=
    (hw.mul hf).intervalIntegrable_of_Icc hab
  have hid : (∫ t in a..b, weight t * factor t) = z b - z a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le hab] using hsolution) hip
  have hle := intervalIntegral.integral_mono_on hab (hiw.const_mul m) (hip.const_mul σ)
    (fun t ht => by nlinarith only [hfactor t ht, hwpos t ht])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hid] at hle
  have hdisp : σ * (z b - z a) ≤ h := by
    calc
      σ * (z b - z a) ≤ |σ * (z b - z a)| := le_abs_self _
      _ = |z b - z a| := by rw [abs_mul, hσ, one_mul]
      _ ≤ h := hbin
  apply (le_div_iff₀ hm).mpr
  nlinarith only [hle, hdisp]

#print axioms nozero_integrated_displacement

end Hilbert16.TerminalModels
