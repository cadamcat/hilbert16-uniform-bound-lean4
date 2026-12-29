import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistoryService
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredLibrary
/-! # Induction over the retained products

At the root, choose the designated member of the primitive calculation.
At a formula or a regular square, keep the measured list of the newly
constructed fields. Restriction, selection, and a change of coordinates
transport that list. Changing the anchors leaves the list unchanged.
Source: `04-calculus.tex:95–127,185–241,623–673,927–939,1068–1144`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.OneRateLayers Hilbert16.EliminationCharts Hilbert16.CleanRoom.Refinement
open JointGrowth JointGrowth.LaterWordsDraft PacketFormula
open scoped Hilbert16.CleanRoom.MeasuredCalculation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

variable {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  {recipe : RootCertificate.Recipe P A}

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

end Hilbert16.CleanRoom.Route
