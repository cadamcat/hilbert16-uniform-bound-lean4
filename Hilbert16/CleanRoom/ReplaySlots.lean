import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.StoreAdmissible
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.BoundedSums
import Hilbert16.CleanRoom.MonomialBounded
import Hilbert16.CleanRoom.AnalyticInput
/-! # The slot comparisons of the replay across a store

The replay compares every slot of the center chart, and the monomials
its later stores read, with slots of the lifted chart, on the frozen
power balls about the lifted anchors. A center store is replayed by its
lifted store. The old comparisons survive, with the anchors shifted past
the skipped ones, and the new slots are compared to an accuracy fixed by
the tree of operations of the store.
Source: `05-elimination.tex:254–300,319–332,425–435`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

section Rooms

variable {n n' k k' k₀ : ℕ} {σ : Fin n → Fin n'} {τF : Fin k → Fin k'}

end Rooms

/-- The monomial of exponent `γ` of a packet field. -/
def monomialValue {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    (Y : RealPacketField T F n b) (γ : Space m) : Space (n + k) → ℝ :=
  fun x => Real.exp (-(∑ j, γ j * Y.scale x j))

end Hilbert16.CleanRoom
