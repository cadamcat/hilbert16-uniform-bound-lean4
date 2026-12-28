import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeDisplacement
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdjustment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFreeComponent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZeroLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Root
/-! # Common products at matched displaced samples -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  {sub : ℕ → ℕ} {compare : SlotComparison source}

/-- Previously or newly inserted free inputs can move with the
ordinary inputs. Only the original free positions are held fixed.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:84–98,387–400`. -/
theorem displaced_component (paired : p.Chronological sub compare) (uncut : E.NoCut)
    (u : ℕ → Space (D.n + D.k)) (small : Tendsto u atTop (𝓝 0))
    (fixed : ∀ a i, u a (Fin.natAdd D.n (D.oldFree i)) = 0) :
    ∀ᶠ a in atTop, D.anchors.point a + u a ∈ p.component a ∧
      ∀ᶠ y in 𝓝 (D.anchors.point a + u a), p.AtPoint y := by
  obtain ⟨r, hr, room⟩ := p.component_room paired.1 uncut (paired.noCut uncut)
  filter_upwards [room, p.component_readings paired.1, small.eventually (ball_mem_nhds _ hr)]
    with a inside germs near
  have here : D.anchors.point a + u a ∈ p.component a := by
    refine inside ⟨?_, fun i => add_eq_left.mpr (fixed a i)⟩
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using near
  exact ⟨here, germs _ here⟩

/-- The selected common room contains both the previous and corrected
free tuples over a fixed ordinary ball. -/
theorem displaced_room (paired : p.Chronological sub compare) (uncut : E.NoCut)
    (C : E.Correction) (V : D.Correction) (clock : C.index = sub ∘ V.index) :
    (p.selectAnchors C.strict V.strict).CorrectionRoom V.regime.choose.point := by
  obtain ⟨r, hr, slice⟩ := p.connected_free_slice paired.1 (E.chain.free_room uncut)
    (D.chain.free_room (paired.noCut uncut))
  have inside : ∀ᶠ a in atTop, D.field.freeInput (V.regime.choose.point a) ∈
      connectedComponentIn p.freeDomain (D.field.freeInput (D.anchors.point (V.index a))) := by
    filter_upwards [V.strict.tendsto_atTop.eventually slice,
      V.small.eventually (ball_mem_nhds _ hr)] with a covered near
    rw [V.regime.choose_spec]
    apply covered
    · apply (dist_pi_lt_iff hr).mpr
      intro i
      change dist ((D.anchors.point (V.index a) + V.offset a) (Fin.natAdd D.n i))
        (D.anchors.point (V.index a) (Fin.natAdd D.n i)) < r
      apply lt_of_le_of_lt (dist_le_pi_dist _ _ _)
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using near
    · intro i
      exact add_eq_left.mpr (V.fixed a i)
  have aligned : ∀ᶠ a in atTop, sub (V.index a) = C.index (id a) :=
    Eventually.of_forall fun a => (congrFun clock a).symm
  have selected := p.sameStage_selectAnchors C.strict V.strict paired.1 strictMono_id aligned
  exact (p.selectAnchors C.strict V.strict).correctionRoom_of_component selected _ inside

/-- Use the identical retained coordinates after both corrections. -/
def corrected (C : E.Correction) (V : D.Correction) : ScheduledPreparedRetention C.result V.result :=
  (p.selectAnchors C.strict V.strict).adjustCoordinates C.small V.small C.fixed V.fixed C.regime V.regime

/-- The suffix comparison now holds at the new independent samples,
with every old instruction and its scheduled operands retained.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,387–400`. -/
theorem corrected_chronological (paired : p.Chronological sub compare) (uncut : E.NoCut)
    (C : E.Correction) (V : D.Correction) (clock : C.index = sub ∘ V.index)
    (shift : ∀ a, p.project (V.offset a) = C.offset a) :
    (p.corrected C V).Chronological id (fun _ _ g => g.zeroCoefficients) := by
  have first : p.Chronological sub (fun _ _ g => g.zeroCoefficients) :=
    paired.of_stage_comparison fun _ _ _ _ stage => stage.zero_coefficients
  have aligned : ∀ᶠ a in atTop, sub (V.index a) = C.index (id a) :=
    Eventually.of_forall fun a => (congrFun clock a).symm
  have selected := p.sameStage_selectAnchors C.strict V.strict first.1 strictMono_id aligned
  have earlier := p.chronological_selectAnchors_of_stage C.strict V.strict first aligned selected
  exact (p.selectAnchors C.strict V.strict).chronological_adjustCoordinates_zero
    C.small V.small C.fixed V.fixed C.regime V.regime earlier (Eventually.of_forall shift)
    (p.displaced_room paired uncut C V clock)

#print axioms displaced_component
#print axioms displaced_room
#print axioms corrected_chronological

end Hilbert16.CleanRoom.ScheduledPreparedRetention
