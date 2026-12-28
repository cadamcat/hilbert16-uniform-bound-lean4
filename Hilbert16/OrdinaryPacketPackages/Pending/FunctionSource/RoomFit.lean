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
import Hilbert16.OrdinaryPacketPackages.Coordinate.Items
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePrepareRoomFit
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.PreparationRooms.Kept
import Hilbert16.Retest.FormalArray
/-! # Room fit and retention of the ordinary function preparation -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The function lists contain all coordinate-source item domains. -/
private theorem coordinate_newItem (I : Input n b) (P : RealPacketField Tag F n b)
    (j : Fin n) (R R' : PacketRequest m n k b) (U : Set (ComplexSpace n))
    (h : PacketRequest.NewItemDomain (coordinateCore P j) R R' U) :
    PacketRequest.NewItemDomain (I.core P) R R' U := by
  rcases h with ⟨t, ht, hn, hU⟩ | ⟨x, hx, hn, hU⟩ | ⟨u, hu, hn, hU⟩
  · exact Or.inl ⟨t, ht, hn, List.mem_cons_of_mem I.domain hU⟩
  · exact Or.inr (Or.inl ⟨x, hx, hn, List.mem_cons_of_mem I.domain hU⟩)
  · exact Or.inr (Or.inr ⟨u, hu, hn, List.mem_cons_of_mem I.domain hU⟩)

/-- The room-fit clause reads the same finite prepared items as the coordinate
preparation. The extra holomorphic-domain guards only strengthen its premise.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–158,623–652. -/
theorem Input.prepare_roomFit (I : Input n b) (P : RealPacketField Tag F n b) :
    PreparationRoomFit P.core (I.core P) I.prepare := by
  classical
  refine ⟨fun _ _ h => I.prepare_mono h, ?_⟩
  intro R R' O hRR hfit href
  by_cases hn : n = 0
  · subst n
    refine ⟨?_, hfit.2.1, ?_⟩
    · intro sign α hα _ x _
      have hx : x = fun j => (b j : ℂ) := Subsingleton.elim _ _
      rw [hx]
      exact (P.core.coefficient sign (α.terminalExponent hα)).contains_germ
    · intro U hU x _
      have hbU : (fun j => (b j : ℂ)) ∈ U := by
        rcases hU with ⟨t, _, _, hU⟩ | ⟨y, _, _, hU⟩ | ⟨u, _, _, hU⟩
        · exact mem_of_mem_nhds (P.core.transitionDomains_nhds t U hU)
        · exact mem_of_mem_nhds (P.core.labelDomains_nhds y U hU)
        · exact mem_of_mem_nhds (P.core.useDomains_nhds u U hU)
      have hx : x = fun j => (b j : ℂ) := Subsingleton.elim _ _
      rwa [hx]
  · let j : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hfitC : OrdinaryRoomFits (coordinateCore P j) (R.overlay O) R' := by
      refine ⟨fun _ _ _ _ => subset_univ _, hfit.2.1, ?_⟩
      intro U hU
      exact hfit.2.2 U (coordinate_newItem I P j _ _ _ hU)
    have hco : (coordinatePrepare R).Refines O := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hs, hl, h14⟩ := href
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, ?_, h14⟩
      · intro x hx
        exact ⟨(hs hx).1, Metric.ball_subset_ball I.radius_le_one (hs hx).2⟩
      · intro x hx
        exact ⟨(hl hx).1, Metric.ball_subset_ball
          (mul_le_mul_of_nonneg_left I.radius_le_one (by norm_num)) (hl hx).2⟩
    exact (coordinatePrepare_roomFit P j).prepare_roomFits R R' O hRR hfitC hco

/-- Cutting every request by one fixed ball retains every fitted comparison
room already inside the later input room. -/
theorem Input.prepare_keepsIn (I : Input n b) (P : RealPacketField Tag F n b) :
    PreparationKeepsFittedRoomsIn (I.core P) I.prepare := by
  intro K L O _ hSmall hLarge _ href
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hs, hl, _⟩ := href
  exact ⟨fun x hx => ⟨hSmall hx, (hs hx).2⟩, fun x hx => ⟨hLarge hx, (hl hx).2⟩⟩

end Hilbert16.OrdinaryPacketPackages.FunctionSource
