import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-!
# Equally spaced cut levels

The levels `c, 2c, …, Kc` cut the positive half-line into the intervals
`(k c, (k + 1) c)` for `k < K` and the ray `(K c, ∞)`.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Set

/-- The value sets between consecutive levels `k c`, and the ray above `K c`. -/
def levelSets (c : ℝ) (K : ℕ) (l : Fin (K + 1)) : Set ℝ :=
  if (l : ℕ) < K then Ioo ((l : ℕ) * c) (((l : ℕ) + 1) * c) else Ioi (K * c)

theorem levelSets_isOpen (c : ℝ) (K : ℕ) (l : Fin (K + 1)) : IsOpen (levelSets c K l) := by
  unfold levelSets; split_ifs
  · exact isOpen_Ioo
  · exact isOpen_Ioi

end Hilbert16.BoxKernels
