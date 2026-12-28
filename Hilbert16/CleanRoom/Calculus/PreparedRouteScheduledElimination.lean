import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEliminationAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEliminationDeferred
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEliminationVisible
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebaseFamilies
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledRootRecords
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
/-! # The exact zero chart for a prepared scalar -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts

/-- Elimination by ordinary dimension, with directional
induction on each of the three assertions at fixed dimension.
Source: `05-elimination.tex:618–673,676–705,984–1030`. -/
theorem ScheduledPreparedRouteLaws.elimination (laws : ScheduledPreparedRouteLaws source)
    (all : ScheduledRebaseFamilies source) (zero : ∀ a, P.value (A.point a) = 0)
    (N : ℕ) : ScheduledEliminationAt source N := by
  induction N using Nat.strong_induction_on with
  | h dim prev =>
    exact ⟨ScheduledEliminationAt.exact_at laws all zero prev,
      fun V => ScheduledEliminationAt.visible_at laws all prev V,
      fun V => ScheduledEliminationAt.deferred_at laws all prev V⟩

/-- Exact elimination at the root of a finite prepared recipe.
The original coordinates start with empty history. All retests,
including the later tests after a promotion, use the same recipe.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:618–625,1018–1030`. -/
theorem local_exact_zero_chart_of_scheduled_records {recipe : RootCertificate.Recipe P A}
    (uniform : UniformRootLaws P.core)
    (positive : P.Positive) (zero : ∀ a, P.value (A.point a) = 0)
    (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (records : ScheduledRootRecords recipe)
    (laws : ScheduledPreparedRouteLaws (recipe.certificate uniform)) :
    Nonempty (ExactZeroChart P A) := by
  let H := records.start uniform positive record
  have step := laws.elimination (records.families uniform positive laws) zero n
  exact step.exactMode H.endpoint rfl le_rfl (fun _ => rfl)
    (fun _ h => (List.not_mem_nil h).elim) (fun _ h => (List.not_mem_nil h).elim)
    (records.family_first uniform positive laws record)

#print axioms ScheduledPreparedRouteLaws.elimination
#print axioms local_exact_zero_chart_of_scheduled_records

end Hilbert16.CleanRoom.Route
