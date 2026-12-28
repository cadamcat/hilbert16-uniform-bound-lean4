import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests

/-!
# `RepresentativeAt.cast`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Arithmetic`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

def RepresentativeAt.cast {Tag : Type} {n : ℕ} {g h : LiftedFunction Tag n}
    {lift : Tag} {x : ComplexSpace n} (heq : g = h) (r : RepresentativeAt g lift x) :
    RepresentativeAt h lift x :=
  heq ▸ r
