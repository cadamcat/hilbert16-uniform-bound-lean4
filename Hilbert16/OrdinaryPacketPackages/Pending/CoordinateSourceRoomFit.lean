import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedRoomFit
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Items
import Hilbert16.OrdinaryPacketPackages.Coordinate.Map
import Hilbert16.OrdinaryPacketPackages.Coordinate.Plan
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Coordinate.Values
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceCuts
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceRadiusKeys
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateTreeFacts
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.Retest.FormalArray
/-! # The coordinate source plan adds no unfitted demand

The source plan of the coordinate core adds the child, parent and background-child uses of the
request's transitions, the fixed zero uses, the band uses of the requested labels, and the zero and
parent labels, and no transitions or requirements. Their coefficient domains on the coordinate core are the
whole space (Coordinate/Values.lean), but the coordinate core lists, item by item, the base domains
of `P` that its preparation and its source plan use, the key domains and the key balls
(Coordinate/Items.lean), so the third conjunct of the room fit asks the room of `O` inside these
sets for every use and every label pair the source plan adds. The source plan cuts
its room to the ball of the least key radius of the request (Pending/CoordinateSourceCuts.lean):
its closed larger box lies in every key domain of every use of the plan, and in the key ball of every
use it adds, whose depth is below that of the item that generates it.
Source: 03-separation.tex:91–98,106–112,1146–1162; 04-calculus.tex:46–77,90–158. -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Set Metric
open Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Fix `K O` with `hO : (coordinatePrepare (src K)).Refines O`; write `ρ :=
coordinateSourceRadius P.core K`. The larger box of `O` lies in that of `coordinatePrepare (src K)`,
inside that of `src K`, which is `(sourceFloor _ K.ordinary).larger ∩ ball germ (2 * ρ)`; so
`closure O.larger ⊆ closedBall germ (2 * ρ)` (`closure_mono`, `Metric.closure_ball_subset_closedBall`).
(1) Every coefficient domain of the coordinate core is `Set.univ`. (2) The requirements of `src K`
are those of `K`, inside those of `O` by `hO` (the preparation keeps them): vacuous. (3) The
overlay `K.overlay O` has the items of `K`; `src K` adds no transition. The closed ball lies in every
set listed for a label or a use which the source plan adds (`coordinateSourceRadius_newLabel_subset`,
`coordinateSourceRadius_newUse_subset`).
source: 03-separation.tex:91–98,106–112,1146–1162; 04-calculus.tex:46–77,90–158.
constants: none. -/
/-- The coordinate source plan adds no demand that a base room does not fit.
Source: 03-separation.tex:91–98,106–112,1146–1162; 04-calculus.tex:46–77,90–158. -/
theorem coordinateSrc_roomFit (P : RealPacketField Tag F n b) (j : Fin n) :
    SourceRoomFit (coordinateCore P j) (fun R => (coordinatePreplan P j R).working)
      (fun R => (coordinateMap P j).prepare ((coordinatePreplan P j R).working)) := by
  intro K O hO
  set src := (coordinatePreplan P j K).working
  set ρ := coordinateSourceRadius P.core K
  set germ := fun j => (b j : ℂ)
  have hwork := fittedSourcePlan_working (coordinateCore P j) K ρ
    (coordinateSourceRadius_pos P.core K)
  have hwork' : src =
      (buildInitialSourcePlan (coordinateCore P j) K).working.withRoom
        (ballRoom (sourceFloor (coordinateCore P j) K.ordinary) ρ
          (coordinateSourceRadius_pos P.core K)) := by
    simpa [src, coordinatePreplan, ρ] using hwork
  have hlarger : O.ordinary.larger ⊆ (coordinatePrepare src).ordinary.larger :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hreqO : ∀ U ∈ (coordinatePrepare src).ordinaryDomainRequirements,
      U ∈ O.ordinaryDomainRequirements :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsub : O.ordinary.larger ⊆ ball germ (2 * ρ) := by
    intro z hz
    have hzO : z ∈ (coordinatePrepare src).ordinary.larger := hlarger hz
    have hzprep : z ∈ src.ordinary.larger ∩ ball germ 2 := by
      simpa [coordinatePrepare, requestWithRoom, ballRoom, germ] using hzO
    have hzsrc : z ∈ (sourceFloor (coordinateCore P j) K.ordinary).larger ∩ ball germ (2 * ρ) := by
      simpa [hwork', PacketRequest.withRoom, ballRoom, germ] using hzprep.1
    exact hzsrc.2
  have hclosure : closure (K.overlay O).ordinary.larger ⊆ closedBall germ (2 * ρ) := by
    change closure O.ordinary.larger ⊆ closedBall germ (2 * ρ)
    exact (closure_mono hsub).trans closure_ball_subset_closedBall
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα _
    have hdom : ((coordinateCore P j).coefficient sign (α.terminalExponent hα)).domain =
        Set.univ := by
      unfold coordinateCore coordinateAtlas coordinateCoefficient
      rfl
    rw [hdom]
    exact subset_univ _
  · intro U hU hfresh
    have hfresh' : U ∉ O.ordinaryDomainRequirements := by
      simpa [PacketRequest.overlay] using hfresh
    have hmem : U ∈ (coordinatePrepare src).ordinaryDomainRequirements := by
      simpa [coordinatePrepare, requestWithRoom, coordinateSource] using hU
    exact absurd (hreqO U hmem) hfresh'
  · intro U hU
    rcases hU with ⟨t, ht, hnt, _⟩ | ⟨x, hx, hnx, hU⟩ | ⟨y, hy, hny, hU⟩
    · exfalso
      have htK : t ∈ K.transitions := by
        rw [← buildInitialSourcePlan_transitions (coordinateCore P j) K]
        have htS : t ∈ src.transitions := by simpa [src] using ht
        rw [hwork'] at htS
        simpa [PacketRequest.withRoom] using htS
      have hntK : t ∉ K.transitions := by
        simpa [PacketRequest.overlay] using hnt
      exact absurd htK hntK
    · exact hclosure.trans (coordinateSourceRadius_newLabel_subset P j K le_rfl hx hnx hU)
    · exact hclosure.trans (coordinateSourceRadius_newUse_subset P j K le_rfl hy hny hU)

end Hilbert16.OrdinaryPacketPackages
