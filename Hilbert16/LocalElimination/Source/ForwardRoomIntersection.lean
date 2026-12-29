import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.CleanRoom.Calculus.FarPaths
import Hilbert16.LocalElimination.TestLaws
/-! # Common free rooms of finitely many forward sources -/

noncomputable section

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Set Filter

/-- The free inputs of a set are reached far along the paths of controlled families
(`Hilbert16.CleanRoom.FarPathFree`): after a request refinement, every controlled family of
every request refining it has one common far threshold past which the free input of every
member lies in the set. Source: 03-separation.tex:78–112; 04-calculus.tex:46–72. -/
def ForwardFreeSet {m n k : ℕ} (F : FlagSignature m k) (b : Space n)
    (V : Set (Space k)) : Prop :=
  Hilbert16.CleanRoom.FarPathFree F b V

/-- Far free inputs in the free room of a parent and in finitely many member rooms are far
free inputs in their common room: the refinements are taken one over the other and the far
thresholds of a family are joined.
Source: 03-separation.tex:78–112; 04-calculus.tex:90–158. -/
theorem ForwardFreeSet.inter_iInter {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {I : Type} [Fintype I] {U : Set (Space k)} {V : I → Set (Space k)}
    (parent : ForwardFreeSet F b U) (members : ∀ i, ForwardFreeSet F b (V i)) :
    ForwardFreeSet F b (U ∩ ⋂ i, V i) :=
  Hilbert16.CleanRoom.FarPathFree.inter parent (Hilbert16.CleanRoom.FarPathFree.iInter members)

end Hilbert16.LocalElimination
