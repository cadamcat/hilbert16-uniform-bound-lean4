import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FittedRoomRetention
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedRoomFit
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.PreparationRoomFitComp
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Items
import Hilbert16.OrdinaryPacketPackages.Coordinate.Plan
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePreplanNewUse
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Plan
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.PlanMonotone
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.PlanRetention
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.RoomFit
import Hilbert16.OrdinaryPacketPackages.Pending.PreparedSourceRoomRetention
import Hilbert16.Retest.FormalArray
/-! # Room fit of the finite ordinary function source preparation -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Fitting the function item lists also fits the retained coordinate lists. -/
theorem Input.coordinateFits (I : Input n b) (P : RealPacketField Tag F n b)
    (j : Fin n) {R R' : PacketRequest m n k b} (h : OrdinaryRoomFits (I.core P) R R') :
    OrdinaryRoomFits (coordinateCore P j) R R' := by
  refine ⟨fun _ _ _ _ => subset_univ _, h.2.1, ?_⟩
  intro U hU
  apply h.2.2 U
  rcases hU with ⟨t, ht, hn, hU⟩ | ⟨x, hx, hn, hU⟩ | ⟨u, hu, hn, hU⟩
  · exact Or.inl ⟨t, ht, hn, List.mem_cons_of_mem _ hU⟩
  · exact Or.inr (Or.inl ⟨x, hx, hn, List.mem_cons_of_mem _ hU⟩)
  · exact Or.inr (Or.inr ⟨u, hu, hn, List.mem_cons_of_mem _ hU⟩)

/-- The function source plan preserves room fit. The compact argument cap
fits every coefficient domain and every added holomorphic-domain guard;
the other guards are the retained coordinate-source domains.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–158,623–652. -/
theorem Input.preplan_roomFit (I : Input n b) (P : RealPacketField Tag F n b) :
    PreparationRoomFit (I.core P) (I.core P) (fun R => (I.preplan P R).working) := by
  refine ⟨fun _ _ h => I.preplan_refines_mono P h, ?_⟩
  intro R R' O hRR hfit hO
  have hU := I.preplan_closure P hO
  refine ⟨fun _ _ _ _ => hU, hfit.2.1, ?_⟩
  intro U hitem
  by_cases hn : n = 0
  · subst n
    intro x _
    have hx : x = fun j => (b j : ℂ) := Subsingleton.elim _ _
    rw [hx]
    rcases hitem with ⟨t, _, _, ht⟩ | ⟨y, _, _, hy⟩ | ⟨u, _, _, hu⟩
    · exact mem_of_mem_nhds ((I.core P).transitionDomains_nhds t U ht)
    · exact mem_of_mem_nhds ((I.core P).labelDomains_nhds y U hy)
    · exact mem_of_mem_nhds ((I.core P).useDomains_nhds u U hu)
  · let j : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hS : ∀ V, PacketRequest.NewItemDomain (coordinateCore P j) R R' V →
        closure O.ordinary.larger ⊆ V := (I.coordinateFits P j hfit).2.2
    rcases hitem with ⟨t, ht, hnt, hUt⟩ | ⟨x, hx, hnx, hUx⟩ | ⟨u, hu, hnu, hUu⟩
    · rcases List.mem_cons.mp hUt with rfl | hUt
      · exact hU
      · have htR : t ∉ R.transitions := fun h => hnt (hO.2.2.2.2.2.2.1 t h)
        exact hS U (Or.inl ⟨t, ht, htR, hUt⟩)
    · rcases List.mem_cons.mp hUx with rfl | hUx
      · exact hU
      · exact coordinatePreplan_newLabel_fits P j hS hx (fun h => hnx (hO.1 h)) U hUx
    · rcases List.mem_cons.mp hUu with rfl | hUu
      · exact hU
      · have hnuR : u ∉ (coordinatePreplan P j R).working.domainUses :=
          fun h => hnu (hO.2.2.2.1 u h)
        exact coordinatePreplan_newUse_fits P j hS hu hnuR U hUu

/-- The source fit and the evaluation fit compose. -/
theorem Input.prep_roomFit (I : Input n b) (P : RealPacketField Tag F n b) :
    PreparationRoomFit P.core (I.core P)
      (fun R => I.prepare (I.preplan P R).working) :=
  PreparationRoomFit.comp I.refines (I.prepare_roomFit P) (I.preplan_roomFit P)

/-- The composite preparation retains fitted comparison rooms. -/
theorem Input.prep_keepsFittedRooms (I : Input n b) (P : RealPacketField Tag F n b) :
    PreparationKeepsFittedRooms (I.core P)
      (fun R => I.prepare (I.preplan P R).working) :=
  preparedSource_keepsFittedRooms (I.core P) (I.core P) I.prepare
    (fun R => (I.preplan P R).working) I.refines (I.preplan_roomFit P)
    (I.preplan_keepsFittedRooms P)
    (fun K L O hKL hOL hfit href =>
      I.prepare_keepsIn P K L O hKL hOL.1 hOL.2 hfit href)

end Hilbert16.OrdinaryPacketPackages.FunctionSource
