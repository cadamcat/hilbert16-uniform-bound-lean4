import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Tails
/-! # Derivative words of a tail demand -/

set_option autoImplicit false

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}

/-- A tail's native derivative words depend monotonically on its requested
words, independently of labels, uses and transitions. -/
def TailDemandReadsWords (T : PacketTailCore C D p π g) : Prop :=
  ∀ {R Q : PacketRequest m n k b} (r : PrefixTailRequest p π R) (q : PrefixTailRequest p π Q),
    R.derivatives ⊆ Q.derivatives → (T.demand R r).derivatives ⊆ (T.demand Q q).derivatives

end Hilbert16.OwningSymbols
