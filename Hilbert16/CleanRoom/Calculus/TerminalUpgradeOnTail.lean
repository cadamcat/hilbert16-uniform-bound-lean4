import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.CleanRoom.Calculus.TerminalShiftedUpgradeClock
import Hilbert16.CleanRoom.Calculus.TerminalOuterProxyClock
import Hilbert16.CleanRoom.Calculus.TerminalGapSpeed
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeReindex
import Hilbert16.CleanRoom.Calculus.TerminalRawGrowthClock
import Hilbert16.CleanRoom.Calculus.TerminalTailShiftClock
import Hilbert16.CleanRoom.Calculus.TerminalProxyGrowthClock
/-! # The finite-margin upgrade of a selected zero subtree

The estimates are applied to a tail of the same selected histories.
Rate and gap conditions choose the tail, and the earlier ray and vertical
column use numerical lengths. Source: `03-separation.tex:91–112,901–1116,1335–1427`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Separation Hilbert16.RootTargets
open Hilbert16.PackageProofs.FirstLeafProbeFamilies
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

/-- The extra comparison with the rate floor uses the width of a single rectangle. -/
def selectedUpgradeClock (v safe rate : ℝ) (depth : ℕ) : ℝ :=
  max v (coupledGrowthClockBound v (rate * Real.log 3 + |safe|) depth) + (rate * Real.log 3 + 1)

/-- Move the safe column back by the width and shift required for this request. -/
def selectedUpgradeMargin (v backstep safe rate : ℝ) (depth : ℕ) : ℝ :=
  let step := rate * Real.log 3 + |safe|
  let K := max v (coupledGrowthClockBound v step depth)
  let width := max (coupledGrowthWidth 0 step depth) 1
  let back := max backstep (safe + rate * Real.log 4 + 1)
  let shift := back + (max 0 K + max 0 width + 4)
  rate * Real.log 3 + 2 + (shift + width)

end Hilbert16.CleanRoom
