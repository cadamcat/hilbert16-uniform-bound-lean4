import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Pending.SeriesHeldWithZeros
import Hilbert16.OwningSymbols.Pending.HeldRequestLeafLaws
/-! # Held demands of background coefficient series

Source: 03-separation.tex:91–112,132–147 and 04-calculus.tex:141–158,280–304.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)

/-- The selected background coefficients carry the cut of their literal
reachable tail, with the fixed zero supply available to earlier requests. -/
theorem backgroundSeries_heldWithZeros (node : Fin m) :
    (backgroundSeries C D i hi node).HeldWithZeros := by
  intro a
  dsimp only [backgroundSeries]
  split
  · exact (backgroundReachableTailCoreOf_heldRequestLaws node).withFixedZeros
  · exact CoefTail.zero_heldWithZeros

end Hilbert16.OwningSymbols
