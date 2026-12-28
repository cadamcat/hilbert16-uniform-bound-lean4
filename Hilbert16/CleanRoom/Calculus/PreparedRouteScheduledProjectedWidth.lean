import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixIterated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthProjection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Root
/-! # Calibrated coordinates through later openings and corrections -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledWidthProjection

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest
open private ScheduledComparedLift.before from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast

variable {J : ScheduledPreparedEndpoint source} (U : ScheduledWidthProjection E D)
    (W : ScheduledWidthProjection D J)

theorem input_comp (x : Space (J.n+J.k)) :
    select (U.ordinary.trans W.ordinary) (U.free.trans W.free) x = U.input (W.input x) := by
  funext i
  induction i using Fin.addCases <;> simp only [input, select_ordinary, select_free] <;> rfl

def comp : ScheduledWidthProjection E J where
  node := U.node.trans W.node
  ordinary := U.ordinary.trans W.ordinary
  free := U.free.trans W.free
  moves := (U.moves.comp W.moves).congr fun x => (U.input_comp W x).symm
  scales := by
    filter_upwards [W.scales, W.moves.eventually U.scales] with x h k
    filter_upwards [h, (W.input.continuous.continuousAt (x := x)).eventually k] with y hy ky i
    rw [U.input_comp]
    exact (hy (U.node i)).trans (ky i)

theorem entry_comp (i : Fin (E.n+E.k)) : (U.comp W).entry i = W.entry (U.entry i) := by
  induction i using Fin.addCases <;> simp only [entry, selectIndex, Fin.addCases_left,
    Fin.addCases_right] <;> rfl

def correct (Z : D.Correction) (uncut : D.NoCut) : ScheduledWidthProjection E Z.result where
  node := U.node
  ordinary := U.ordinary
  free := U.free
  moves := U.moves.comp (ScheduledComparedLift.before Z uncut)
  scales := (ScheduledComparedLift.before Z uncut).eventually U.scales

variable (p : ScheduledPreparedRetention E D)

def ord (pass : p.Passive) : Fin E.n ↪o Fin D.n where
  toEmbedding := p.ordinary
  map_rel_iff' := by
    intro i j
    change (p.ordinary i).val ≤ (p.ordinary j).val ↔ i.val ≤ j.val
    rw [pass.1, pass.1]
    omega

theorem project (pass : p.Passive) (x : Space (D.n+D.k)) : select (ord p pass) p.free x = p.project x := by
  rw [p.project_eq]
  rfl

/-- A later chronological retest is a projection for any earlier
width. Scale agreement is required as a germ at the independent
position. Source: `05-elimination.tex:233–269,345–378,836–849`. -/
def retained (pass : p.Passive) (history : ScheduledPreparedRetention.Iterated E p)
    (reads : ∀ᶠ x in D.sourceFilter, ∀ᶠ y in 𝓝 x, p.AtPoint y) : ScheduledWidthProjection E D where
  node := p.node
  ordinary := ord p pass
  free := p.free
  moves := history.maps.congr fun x => (project p pass x).symm
  scales := by
    filter_upwards [reads] with x h
    filter_upwards [h] with y hy i
    rw [project]
    exact hy.scale i


#print axioms input_comp
#print axioms comp
#print axioms entry_comp
#print axioms correct
#print axioms ord
#print axioms project
#print axioms retained

end Hilbert16.CleanRoom.Route.ScheduledWidthProjection
