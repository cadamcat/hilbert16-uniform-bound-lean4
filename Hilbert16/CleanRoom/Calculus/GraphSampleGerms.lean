import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
/-! # Local germs on the comparison graph -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {n k q : ℕ}

/-- The selected old tail and the new raw have the same local germ
after composition with this actual graph representative.
Source: `04-calculus.tex:1012–1048,1068–1105`. -/
def RawGermOnGraph {Lift : Type} {levels : LiftedVectorFunction Lift (n + k) q}
    (erase : Lift → Tag) (f : LiftedFunction Tag ((n + q) + k))
    (g : LiftedFunction Lift (n + k)) {lift : Lift} {y : ComplexSpace (n + k)}
    (rep : VectorRepresentativeAt levels lift y) (result : RepresentativeAt g lift y) : Prop :=
  ∃ raw : RepresentativeAt f (erase lift) (ordinaryGraphInput y rep.value),
    g.value result.representative =ᶠ[𝓝 y]
      fun y' => f.value raw.representative (ordinaryGraphInput y' (levels.value rep.representative y'))

end Hilbert16.CleanRoom
