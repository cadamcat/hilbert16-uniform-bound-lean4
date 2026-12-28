import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Plan
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePreplanNewUse
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePreplanRefines
import Hilbert16.Retest.FormalArray
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Set
open Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `prepare_refines` is `coordinatePreplan_refines_mono`. For `prepare_roomFits` take
`hRR'`, the fit `hfit : OrdinaryRoomFits Q (R.overlay O) R'` and `hO : (src R).Refines O`, and prove
the three clauses of `OrdinaryRoomFits Q O (src R')`. (1) Every coefficient domain of the coordinate
core is `Set.univ` (`coordinateCoefficient`). (2) The source plan keeps the requirements of `R'`
(`buildInitialSourcePlan_requirements`, `rfl`); the requirements of `R.overlay O` are those of `O`,
so this is `hfit.2.1`. (3) Let `S := closure O.ordinary.larger`; `NewItemDomain Q (R.overlay O) R'`
is `NewItemDomain Q R R'` (`change`: the overlay keeps the items of `R`), so `hfit.2.2` is the
hypothesis `hS` of `coordinatePreplan_newUse_fits`. A new transition of `src R'` over `O` is one of
`R'` over `R` (the transitions of `src R` are those of `R`, inside those of `O` by `hO`): `hfit.2.2`.
A new label pair of `src R'` over `O` is not one of `src R ⊆ O`: `coordinatePreplan_newLabel_fits`.
A new use of `src R'` over `O` is not a use of `src R ⊆ O`: `coordinatePreplan_newUse_fits`.
source: 03-separation.tex:91–98,106–112,1146–1162; 04-calculus.tex:46–77,300–301.
constants: none. -/
/-- The fitted source plan of the coordinate core has the room-fit clause of the coordinate core
onto itself: it is monotone, and a room that fits the items a later request adds fits every item its
source plan adds.
Source: 03-separation.tex:91–98,106–112,1146–1162; 04-calculus.tex:46–77,101–158,300–301. -/
theorem coordinatePreplan_roomFit (P : RealPacketField Tag F n b) (j : Fin n) :
    PreparationRoomFit (coordinateCore P j) (coordinateCore P j)
      (fun R => (coordinatePreplan P j R).working) := by
  refine ⟨fun R R' h => coordinatePreplan_refines_mono P j h, ?_⟩
  intro R R' O hRR' hfit hO
  refine ⟨fun sign α h _ => subset_univ _, hfit.2.1, ?_⟩
  intro U hitem
  have hS : ∀ V, PacketRequest.NewItemDomain (coordinateCore P j) R R' V →
      closure O.ordinary.larger ⊆ V := hfit.2.2
  rcases hitem with ⟨t, ht, hnot_t, hUt⟩ | ⟨x, hx, hnot_x, hUx⟩ | ⟨u, hu, hnot_u, hUu⟩
  · have htR : t ∉ R.transitions := fun h => hnot_t (hO.2.2.2.2.2.2.1 t h)
    exact hS U (Or.inl ⟨t, ht, htR, hUt⟩)
  · exact coordinatePreplan_newLabel_fits P j hS hx (fun h => hnot_x (hO.1 h)) U hUx
  · have hnot_u_R : u ∉ (coordinatePreplan P j R).working.domainUses :=
      fun h => hnot_u (hO.2.2.2.1 u h)
    exact coordinatePreplan_newUse_fits P j hS hu hnot_u_R U hUu

end Hilbert16.OrdinaryPacketPackages
