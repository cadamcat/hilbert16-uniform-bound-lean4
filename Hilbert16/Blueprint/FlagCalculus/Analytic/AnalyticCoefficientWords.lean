import Hilbert16.Blueprint.FlagCalculus.Analytic.TupleIncrementSupportPrefix

/-!
# `analyticCoefficientWords`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Analytic`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The actual finite ordered coefficient fiber supplied by the support
theorem. Coloring its slots by a finite input tuple remains finite. -/
def analyticCoefficientWords (A : PacketTuple C s) (sign : Bool)
    (ν : Retest.FlagExponent m) : Finset (List (Retest.FlagExponent m)) :=
  (Retest.finite_coefficientWords (tupleIncrementSupport_prefix A sign).isPWO
    (fun _ h => h.1) ν).toFinset
