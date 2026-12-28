import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Matching.JetLifts.BoundedTerminalJetCorner
import Hilbert16.Blueprint.Matching.UnboundedRecords.CommonFlagPacketSystem
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledElimination
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledRootRecords
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
import Hilbert16.FramePolynomial.Pending.CanonicalFramePolyPath.Design.RouteLedger
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Construction
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PreparedNativeRecipeCertificate
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ConstructedSelection
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ConstructedSourceSelection
/-! # Exact elimination for the prepared terminal sequence -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.Route

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable [Hilbert16.CleanRoom.ScheduledRecords]
variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- The prepared root supplies the retained records of the exact chart argument.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:618–625`. -/
theorem local_exact_zero_chart_of_scheduled {recipe : RootCertificate.Recipe P A}
    (uniform : UniformRootLaws P.core) (_eligible : recipe.PreparedEligible)
    (positive : P.Positive) (zero : ∀ a, P.value (A.point a) = 0)
    (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (records : ScheduledRootRecords recipe)
    (laws : ScheduledPreparedRouteLaws (recipe.certificate uniform)) :
    Nonempty (ExactZeroChart P A) := by
  exact local_exact_zero_chart_of_scheduled_records (recipe := recipe) uniform positive zero
    record records laws

#print axioms local_exact_zero_chart_of_scheduled

end Hilbert16.CleanRoom.Route

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.RawPackets Hilbert16.RawPacketCovers Hilbert16.TerminalAtlas
open Hilbert16.CleanRoom Hilbert16.CleanRoom.Route

/-- Apply the exact chart theorem to the very root carrying
the scheduled histories of the selected terminal sequence.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:618–625,1038–1055`. -/
theorem preparedTerminalExactElimination_proof : PreparedTerminalExactElimination := by
  intro a n m extra S E G sequence zeros divergent start retained
  letI : ScheduledRecords := retained
  let root := start.root
  exact fun zero records laws =>
    local_exact_zero_chart_of_scheduled root.uniform root.eligible root.positive zero
      root.recorded records laws

theorem terminal_sequential_resolution_of_prepared_calculus
    (calculus : PreparedTerminalCalculus) (a n m : ℕ) (S : OpenSystem a n m) (E : TerminalSystem S) :
    TerminalSequentialResolution S :=
  terminal_sequential_resolution_of_route_ledger preparedTerminalExactElimination_proof calculus a n m S E

#print axioms preparedTerminalExactElimination_proof
#print axioms terminal_sequential_resolution_of_prepared_calculus

end Hilbert16.FramePolynomial
