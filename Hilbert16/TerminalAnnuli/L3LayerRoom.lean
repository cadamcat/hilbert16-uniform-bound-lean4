import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.L3Flat
import Hilbert16.TerminalAnnuli.LogLayerSpec
/-!
# The one-rate room of a straightening cell

With an ordinary center at the cell center, a bounded clock ratio and small
fast and slow amplitudes, the reassembled one-rate profiles stay in the
domain of the (flat) straightened factor, both with and without the fast
layers.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.AdditivePrimitives

namespace L3Setup

variable {nL nR k r : ℕ} {S0 : Finset (Fin r)} (T : L3Setup k r S0)

/-- The exponent bound of the one-rate room. -/
def layerExp (Wc ρη slack sR : ℝ) : ℝ :=
  T.βmax * ((|Wc| + ρη) * (1 + slack) + (sR + 2 * slack))

end L3Setup

end Hilbert16.TerminalAnnuli
