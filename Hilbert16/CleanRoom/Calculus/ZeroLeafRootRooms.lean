import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FirstLeafBackgroundDomains
import Hilbert16.CleanRoom.Calculus.PositiveZeroEarlierRooms
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.Pending.BackgroundChildrenRoom
import Hilbert16.Separation.Pending.ChildRequestRoomFits
/-! # The ordinary room of a chain to a negative label

The finite item domains of a prefix chain and the terminal coefficient domains of its background
children contain one small ball about the ordinary germ. This supplies the root and child fits
for chains to negative labels.
Source: `03-separation.tex:91–98,1065–1116,1146–1162,1211–1256`; `04-calculus.tex:505–511`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

open private leafChainAllItems_ball leafChain_root_mem leafChain_child_mem
  from Hilbert16.CleanRoom.Calculus.PositiveZeroEarlierRooms

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The root and child requests along any fixed exponent fit a sufficiently small ordinary room.
The same ball works for smaller rooms along the chain, for each choice of the collar parameter. -/
theorem exists_chainRootFits_room (C : PacketCore Tag F n b) (ν : Retest.FlagExponent m) :
    ∃ r : ℝ, 0 < r ∧ ∀ R₀ : PacketRequest m n k b,
      closure R₀.ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r → ChainRootFitsAt C R₀ ν := by
  let ell := exponentCoordinates m ν
  let center : ComplexSpace n := fun j => (b j : ℂ)
  obtain ⟨rItems, hItems, domains⟩ := leafChainAllItems_ball C ell
  obtain ⟨rBackground, hBackground, backgrounds⟩ := Metric.eventually_nhds_iff_ball.mp
    (background_children_room_eventually C (packetLastBand C) ell)
  obtain ⟨rAtlas, hAtlas, atlas⟩ := exists_packetLeafBackgroundRoom C ell
  let r := min rItems (min (rBackground / 2) rAtlas)
  have main := Metric.closedBall_subset_closedBall (x := center) (show r ≤ rItems from min_le_left _ _)
  have atlasRoom := Metric.closedBall_subset_closedBall (x := center)
    (show r ≤ rAtlas from (min_le_right _ _).trans (min_le_right _ _))
  have shrink : Metric.closedBall center r ⊆ Metric.ball center rBackground :=
    (Metric.closedBall_subset_closedBall (show r ≤ rBackground / 2 from
      (min_le_right _ _).trans (min_le_left _ _))).trans
      (Metric.closedBall_subset_ball (half_lt_self hBackground))
  refine ⟨r, lt_min hItems (lt_min (half_pos hBackground) hAtlas), fun R₀ hR₀ => ⟨?_, ?_⟩⟩
  · intro U hU
    exact hR₀.trans (main.trans (domains U (leafChain_root_mem C R₀ ell hU)))
  · intro p hp R' smaller c hc ε hε
    have hc_le : c ≤ ell p := hc.elim (fun h => h.le) (fun h => h.2.le)
    have within := (closure_mono smaller).trans hR₀
    refine ⟨childRequestAt_roomFits R' hp ell c ε hε within hc_le ?_ ?_,
      atlas.childFits R'.refines_refl (within.trans atlasRoom) hε (Set.mem_insert_iff.mpr hc)⟩
    · intro l sign a ha hbudget z hz
      exact backgrounds z (shrink hz) p l sign a ha hbudget
    · intro U hU
      exact main.trans (domains U (leafChain_child_mem C R' ell p c (Set.mem_insert_iff.mpr hc) ε hε hU))

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.exists_chainRootFits_room
