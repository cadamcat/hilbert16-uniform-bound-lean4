import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Cast
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests

/-!
# `RepresentativeAt.cast_value`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Arithmetic`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

@[simp]
theorem RepresentativeAt.cast_value {Tag : Type} {n : ℕ} {g h : LiftedFunction Tag n}
    {lift : Tag} {x : ComplexSpace n} (heq : g = h) (r : RepresentativeAt g lift x) :
    (r.cast heq).value = r.value := by
  cases heq
  rfl
