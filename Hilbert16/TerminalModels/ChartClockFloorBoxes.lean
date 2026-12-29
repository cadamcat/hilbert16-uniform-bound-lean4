import Mathlib.Data.Finset.Max
import Hilbert16.TerminalModels.ChartClockFloors
import Hilbert16.TerminalModels.ChartClockBoxes
/-! # Nozero boxes under a chart-clock floor

A negative pure-time profile is at most `ε` at a positive chart-clock floor.
The strictest later tolerance is the largest ratio `(η / ε) ^ (1 / r)`.
Above that multiple of the floor every such profile is smaller than `η`, so
the nozero box restricts. Where the floor is zero the coefficient vanishes,
and the box already meets every later tolerance. The simple-root gap is not
changed by either cut.
Source: 09-subdivision.tex:113–146,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Hilbert16.Blueprint Finset
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem smallness_ratio_ge_one {η ε r : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hle : η ≤ ε) (hr : r < 0) : 1 ≤ (η / ε) ^ r⁻¹ :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos hη hε)
    ((div_le_one hε).mpr hle) (inv_nonpos.mpr (le_of_lt hr))

def chartClockZeroFloorBase (P : ScalarIdentityPiece A) : Set (Space a) :=
  negClockGoodBase P \ chartClockPositiveFloorBase P

theorem chartClockZeroFloorBase_definable (P : ScalarIdentityPiece A) :
    GloballySubanalytic (chartClockZeroFloorBase P) := by
  convert (negClockGoodBase_definable P).inter
      (chartClockPositiveFloorBase_definable P).compl using 1
  ext p
  simp only [chartClockZeroFloorBase, mem_sdiff, mem_inter_iff, mem_compl_iff]

theorem chartClockFloor_zero_of_mem (P : ScalarIdentityPiece A) {p : Space a}
    (hp : p ∈ chartClockZeroFloorBase P) : chartClockFloor P p = 0 := by
  have hbase : p ∈ negClockGoodBase P := hp.1
  have hnn := chartClockFloor_nonneg P hbase
  have hnot : ¬ 0 < chartClockFloor P p := by
    intro hlt
    exact hp.2 ⟨hbase, hlt⟩
  exact le_antisymm (le_of_not_gt hnot) hnn

end Hilbert16.TerminalModels
