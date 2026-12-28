import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredRecord
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistoryService
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.ScheduledRootRecords
import Hilbert16.CleanRoom.Calculus.ScheduledSweptList
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredLibrary
/-! # Induction over the retained products

At the root, choose the designated member of the primitive calculation.
At a formula or a regular square, keep the measured list of the newly
constructed fields. Restriction, selection, and a change of coordinates
transport that list. Changing the anchors leaves the list unchanged.
Source: `04-calculus.tex:95–127,185–241,623–673,927–939,1068–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.OneRateLayers Hilbert16.EliminationCharts Hilbert16.CleanRoom.Refinement
open JointGrowth JointGrowth.LaterWordsDraft PacketFormula
open scoped Hilbert16.CleanRoom.MeasuredCalculation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem _root_.Hilbert16.CleanRoom.Refinement.MeasuredLibrary.recorded {X : PacketCore Tag F n b}
    (member : MeasuredLibrary X (fun _ : Fin 1 => FrameAtom.context X)) :
    ScheduledPreparedRecorded X (fun _ : Fin 1 => X) := by
  obtain ⟨V, near, order, law⟩ := member
  exact law.recorded (fun _ => subset_rfl)

variable {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  {recipe : RootCertificate.Recipe P A}

/-- The initial list and each eligible retest use the occurrence
obtained in that particular construction. -/
theorem scheduledRoots_of_occurrences
    (initial : MeasuredLibrary P.core (fun _ : Fin 1 => FrameAtom.context P.core))
    (rebuild : ∀ (S : FlagSaturation (packetOrdinaryFlag P.core A)) (free : Fin k ↪o Fin S.freeCount),
      P.Positive → FloorPlan.eligible S free →
      ∃ test : Joint.PreparedTested (P := P) (A := A) recipe.frame.1 recipe.expression S free,
        MeasuredLibrary test.field.core (fun _ : Fin 1 => FrameAtom.context test.field.core)) :
    ScheduledRootRecords recipe where
  initial := initial.recorded
  retested S free positive eligible := by
    obtain ⟨test, member⟩ := rebuild S free positive eligible
    exact ⟨test, member.recorded⟩

/-- The two extension steps read the measured input list on the current
product. Positivity of every slot is needed only for a regular square. -/
structure MeasuredExtensions : Prop where
  formula : ∀ {T : Type} {l r j d : ℕ} {G : FlagSignature l j} {c : Space r}
    {Y : Fin (d + 1) → RealPacketField T G r c} {B : PacketRegimeWitness (Y 0).core},
    ScheduledPreparedRawReady Y →
    ∀ f : PacketFormula (d + 1) r l j, Stage.wellFormed Y B f →
      Nonempty (ScheduledPreparedState.Reading Y B (f.value Y))
  regular : ∀ {T : Type} {l r j q d : ℕ} {G : FlagSignature l j} {c : Space r} {u : Space q}
    {Y : Fin (d + 1) → RealPacketField T G (r + q) (Fin.append c u)} (B : PacketRegimeWitness (Y 0).core),
    ScheduledMeasuredRecord (Y 0).core (fun i => (Y i).core) →
    ∀ (idx : Fin q → Fin (d + 1)) (ready : Stage.SolverReady Y) (reg : Stage.Regular Y idx),
      Nonempty (ScheduledPreparedRegularStep (Stage.system Y idx ready reg) Y B)

theorem MeasuredExtensions.laws (steps : MeasuredExtensions) (source : RootCertificate P A) :
    ScheduledPreparedRouteLaws source where
  formation H f valid := steps.formula H.ready f valid
  solves H idx reg := steps.regular _ H.ready.1 idx H.solverReady reg

/-- The same choice of retained lists serves the original and the
retested roots throughout a finite history. -/
theorem calculus_of_measured (uniform : UniformRootLaws P.core) (roots : ScheduledRootRecords recipe)
    (steps : MeasuredExtensions) :
    ∃ records : ScheduledRecords,
      letI := records
      ScheduledRootRecords recipe ∧ ScheduledPreparedRouteLaws (recipe.certificate uniform) :=
  ⟨MeasuredCalculation.records, roots, steps.laws _⟩

#print axioms MeasuredLibrary.recorded
#print axioms scheduledRoots_of_occurrences
#print axioms MeasuredExtensions.laws
#print axioms calculus_of_measured

end Hilbert16.CleanRoom.Route
