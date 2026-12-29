import Hilbert16.TerminalModels.TerminalStateBinPieces
import Hilbert16.TerminalModels.ContactChartBoxes
/-! # A frame for one contact chart before the later tolerance

The contact width and the chart room are fixed before `η`. The new exponent
is 1, the factor radius is twice the chart room, and the nozero margin is
the value at that fixed width. A later tolerance only chooses a thinner bin
and the state centers.
Source: 09-subdivision.tex:113–146,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)
open Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A smaller positive bin only improves the scaled nozero margin. -/
theorem contact_margin_le_bin {q width ρ : ℝ} (hwidth : 0 < width) (hρ : 0 < ρ)
    (hle : ρ ≤ width) :
    min (1 : ℝ) ((1 + width) ^ q) ≤ min 1 ((1 + ρ) ^ q) := by
  have h1ρ : (1 : ℝ) ≤ 1 + ρ := by linarith
  have h1w : (1 : ℝ) ≤ 1 + width := by linarith
  by_cases hq : 0 ≤ q
  · rw [min_eq_left (Real.one_le_rpow h1w hq), min_eq_left (Real.one_le_rpow h1ρ hq)]
  · have hq' : q < 0 := lt_of_not_ge hq
    have hρpos : 0 < 1 + ρ := by linarith
    have hpow : (1 + width) ^ q ≤ (1 + ρ) ^ q :=
      Real.rpow_le_rpow_of_nonpos hρpos (by linarith : 1 + ρ ≤ 1 + width) hq'.le
    have hwle : (1 + width) ^ q ≤ 1 := by
      simpa [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) h1w hq'.le
    have hρle : (1 + ρ) ^ q ≤ 1 := by
      simpa [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) h1ρ hq'.le
    rw [min_eq_right hwle, min_eq_right hρle]
    exact hpow

end Hilbert16.TerminalModels
