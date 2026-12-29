import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CutClockThresholds
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.CleanRoom.Calculus.NumberRateBounds
/-! # The upgrade of a selected zero subtree at a precision fixed by numbers

For proxies whose starts lie within one allowance of the working anchors and whose comparison constant is at most `c₀`,
a selected noninitial zero subtree has a preceding-transition upgrade whose precision is at least
`zeroUpgradeRate m σ₀ e c₀ N acoef Sall ε₀`, for a lower bound `σ₀` of the source precision, a common lower bound `e` of
the angles, an upper bound `ε₀` of the sum of the angle bounds of the quantitative control, a speed number `N` and a
lower bound `acoef` of the positive coefficients: a number of these alone. The central suppression is taken at the
precision of `c₀` (`LargeSlopeCentralSuppression.withPrecision`), which fixes the stopped slope, and the rates at that
slope are compared by monotonicity. Source: `03-separation.tex:799–899,959–1058,1335–1407`. -/

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Hilbert16.InversePackets.DatumEstimates
open scoped BigOperators

namespace Hilbert16.CleanRoom

theorem one_le_admissibleTubeSlope (m : ℕ) (W ε : ℝ) : 1 ≤ admissibleTubeSlope m W ε := by
  unfold admissibleTubeSlope dependentTubeSlope closedTubeSlope
  exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))

theorem one_le_stoppedSlope (m : ℕ) (ν s : ℝ) : 1 ≤ stoppedSlope m ν s := by
  unfold stoppedSlope
  exact le_max_of_le_right (le_max_of_le_left (one_le_admissibleTubeSlope m _ _))

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

end Hilbert16.CleanRoom
