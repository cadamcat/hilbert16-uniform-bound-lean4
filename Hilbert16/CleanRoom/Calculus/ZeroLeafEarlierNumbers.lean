import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.CleanRoom.Calculus.TerminalGrowthGeometryClock
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeReindex
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierFold
/-! # The common numbers for a finite sequence of earlier children

The common angles, decay rates and clock bounds are fixed as the
children are ordered. Each actual selected family can pass to a tail
when its next upgrade is proved.
Source: `03-separation.tex:91–112,1236–1264,1336–1354`.
-/

noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

/-- The numbers of the chosen upgrade of one earlier child. -/
structure EarlierUpgradeNumbers where
  precision : ℝ
  angle : ℝ
  clock : ℝ
  positive_precision : 0 < precision
  positive_angle : 0 < angle

end Hilbert16.CleanRoom.Cleanup
