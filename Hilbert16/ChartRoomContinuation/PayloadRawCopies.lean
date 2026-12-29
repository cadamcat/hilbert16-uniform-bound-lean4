import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.PayloadCore
/-! # Representatives of polynomial payload raws at retained determinations -/

noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- At each tag a raw representative can be copied with its original
independent-input domain and function. -/
def RawRepresentativeCopies {d : ℕ} (g : LiftedFunction Tag d) : Prop :=
  ∀ tag (r : g.Representative), ∃ q : g.Representative,
    g.tag q = tag ∧ g.domain q = g.domain r ∧ g.value q = g.value r

end Hilbert16.FramePolynomial.ChartRoomAssembly
