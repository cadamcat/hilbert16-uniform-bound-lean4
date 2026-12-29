import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceCuts
import Hilbert16.Blueprint.FlagCalculus.SourceTuples
import Hilbert16.OrdinaryPacketPackages.Coordinate.Map
import Hilbert16.OrdinaryPacketPackages.Pending.FittedCoordinateItemReceipt
/-!
# Finite request plans of the ordinary coordinate leaf

The plan of a request `R` is the fitted source plan of the coordinate core
(`fittedSourcePlan` of `buildInitialSourcePlan`: the coordinate tree truncations,
their child uses, the source background truncations and their child uses, on the
source floor of the room of `R` cut to the ball of the coordinate source radius of
`R`) overlaid on the plan of `P` for the prepared request. The
background truncations are those of the plan of `P`: their terms are among the
source background terms, whose child uses the source plan contains, and the
transported bounds of `P` use exactly these truncations.
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:46–77,101–158.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The source plan of the coordinate core, on its fitted room: the source floor of the room of
the request cut to the ball of the least key radius of the request (Pending/CoordinateSourceCuts.lean).
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,101–158. -/
abbrev coordinatePreplan (P : RealPacketField Tag F n b) (j : Fin n) (R : PacketRequest m n k b) :
    PlannedPacketRequest (coordinateCore P j) R :=
  (fittedSourcePlan (coordinateCore P j) R (coordinateSourceRadius P.core R)
    (coordinateSourceRadius_pos P.core R)).toPlannedPacketRequest

/-- The coordinate core restricts `P`: same background atlases, backgrounds,
logarithms, lifts and real domain. -/
def coordinateRestriction (P : RealPacketField Tag F n b) (j : Fin n) :
    PacketRestriction P.core (coordinateCore P j) where
  backgroundAtlas := rfl
  background := rfl
  logarithm := rfl
  lift := rfl
  real_subset := fun _ h => h
  cofinal := fun R => ⟨R, PacketRequest.refines_refl R, fun T =>
    Filter.Eventually.of_forall T.point_admissible⟩

end Hilbert16.OrdinaryPacketPackages
