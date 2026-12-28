import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.Elimination.DerivativeCenter.DerivativeCoordinate
import Hilbert16.Blueprint.Elimination.DerivativeCenter.InsertZeroWidth
import Hilbert16.Blueprint.Elimination.DerivativeCenter.LastOrdinary
import Hilbert16.Blueprint.Elimination.DerivativeCenter.RemoveWidth
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.ChronologicalReplayDomains.RegularReplay.Blocks
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `insertZeroWidth_removeWidth_eq_of_lastOrdinary_zero`

One declaration of `Hilbert16.Blueprint.Elimination.DerivativeCenter`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

end Elimination

namespace Packages

open Elimination

end Packages

namespace Elimination

open Set Filter
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space (n + 1)}
  {P : RealPacketField Tag F (n + 1) b} {limit : OrdinaryPacketLimit P}
  {A : PacketRegimeWitness P.core} (C : DerivativeCoordinate P limit A)

/-- When `lastOrdinary x = 0`, removing and reinserting the zero width slot
recovers `x` identically. -/
theorem insertZeroWidth_removeWidth_eq_of_lastOrdinary_zero {n k : ℕ}
    {x : Space ((n + 1) + k)} (hx : lastOrdinary x = 0) :
    insertZeroWidth (removeWidth x) = x := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · simpa [insertZeroWidth, removeWidth, sourceBlock, lastOrdinary] using hx.symm
    · simp [insertZeroWidth, removeWidth, sourceBlock, Fin.init]
  · simp [insertZeroWidth, removeWidth, unknownBlock]
