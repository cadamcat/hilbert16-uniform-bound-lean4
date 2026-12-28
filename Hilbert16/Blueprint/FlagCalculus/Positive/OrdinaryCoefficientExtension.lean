import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations

/-!
# `ordinaryCoefficientExtension`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Positive`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Extend an ordinary coefficient without adding free dependence. -/
def ordinaryCoefficientExtension (f : ComplexSpace n → ℂ) : ComplexSpace (n + k) → ℂ :=
  fun x => f (fun j => x (Fin.castAdd k j))
