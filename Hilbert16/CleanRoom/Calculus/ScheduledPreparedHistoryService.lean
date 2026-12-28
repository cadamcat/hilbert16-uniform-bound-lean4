import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedEvaluation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawPullback
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Scheduled records along reached charts -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
variable {q w : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {R₀ : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R₀.problem}
  {Gx : LiftedImplicitGraph S R₀ branch}

variable {old : Fin (d + 1 + w) → RealPacketField Tag F (n + q) (Fin.append b u)}

/-- The prepared library's realized raw slots retain their joint list
and the positive context on the selected graph.
Source: `04-calculus.tex:210–241,943–953,1068–1105`. -/
theorem ScheduledPreparedRawLibrary.ready_of_context
    (h : ScheduledPreparedRawLibrary Gx old)
    (positive : (old 0).Positive) : ScheduledPreparedRawReady h.slots := by
  let index := (Stage.RawLibrary.index d w).symm
  have first : index 0 = 0 := Fin.ext rfl
  have frame (i : Fin (d + w + 1)) := h.choose_spec.2.1 (index i)
  have domain (i : Fin (d + w + 1)) :
      (h.slots i).core.realDomain = (h.slots 0).core.realDomain := (frame i).2.2
  refine ⟨?_, ?_, ?_, domain⟩
  · change ScheduledPreparedRecorded (h.cores (index 0)) (fun i => h.cores (index i))
    rw [first]
    exact h.recorded.select index
  · have atHead : (old (index 0)).Positive := by simpa only [first] using positive
    intro sign
    exact ((h.pulled (index 0)).leading sign 0 (atHead sign)).1
  · intro i
    have same : (h.slots i).core.backgroundAtlas = (h.slots 0).core.backgroundAtlas := (frame i).1
    refine ⟨same, ?_, (frame i).2.1, (h.pulled (index i)).lift.trans (h.pulled (index 0)).lift.symm,
      (domain i).subset, fun r => ⟨r, r.refines_refl, fun t => ?_⟩⟩
    · funext sign j l
      rw [(h.slots i).core.background_raw_identity, (h.slots 0).core.background_raw_identity, same]
    · exact Eventually.of_forall fun a => (domain i).symm.subset (t.point_admissible a)

#print axioms ScheduledPreparedRawLibrary.ready_of_context

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open JointGrowth.LaterWordsDraft PacketFormula Route

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- Each constructor after a start transports the scheduled record of
the actual stored fields. Source: `04-calculus.tex:185–241,662–673,1068–1087`. -/
theorem ScheduledPreparedChain.ready (H : ScheduledPreparedChain source free Y B) : ScheduledPreparedRawReady Y := by
  refine ⟨?_, H.solverReady.2.1 0, H.solverReady.2.2⟩
  induction H with
  | start _ _ scheduled => exact scheduled
  | startRetested _ scheduled => exact scheduled
  | absorb _ _ _ read _ _ => exact read.stored_rawReady.1
  | move _ _ step _ => exact step.prepared
  | narrow _ _ _ prepared cut _ => exact cut.scheduledRecorded prepared
  | implicit _ _ _ _ step _ => exact step.prepared.1
  | adjust _ _ _ _ _ ih => exact ih
  | subsequence _ _ _ ih => exact ih

/-- Raw pullbacks keep the selected context positive even when one
of the other slots has a negative exponent.
Source: `04-calculus.tex:191–209,210–241,1068–1087`. -/
theorem ScheduledPreparedRawStack.ready (H : ScheduledPreparedRawStack source free Y B) : ScheduledPreparedRawReady Y := by
  induction H with
  | start history => exact history.ready
  | store _ _ _ read _ => exact read.stored_rawReady
  | move _ _ step ih => exact step.ready ih.2.1
  | narrow _ _ _ prepared cut _ => exact cut.scheduledRawReady prepared
  | subsequence _ _ _ ih => exact ih

/-- Once a particular list has been selected, a store on its own
chart gives the requested formula reading on the reached product.
Source: `04-calculus.tex:191–209,223–241,623–652`. -/
theorem Route.ScheduledPreparedFormationKeepsChartOn.formation
    (formation : ScheduledPreparedFormationKeepsChartOn source) : ScheduledPreparedFormationOn source := by
  intro Tag m n k d F b free Y B H f valid
  have ready := H.ready
  obtain ⟨V, near, order, listed⟩ := ready.1.served
  obtain ⟨read, _⟩ := formation H ready V near order listed f valid
  exact ⟨read⟩

/-- The selected graph and its projected clock give the next reached
history. Source: `04-calculus.tex:210–241,927–939,1068–1087`. -/
theorem Route.ScheduledPreparedRouteLaws.historyStep (laws : ScheduledPreparedRouteLaws source)
    {q : ℕ} {u : Space q} {Z : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
    {A' : PacketRegimeWitness (Z 0).core} (H : ScheduledPreparedChain source free Z A')
    (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Z idx) :
    ∃ step : ScheduledPreparedRegularStep (Stage.system Z idx H.solverReady reg) Z A',
      Nonempty (ScheduledPreparedChain source free step.slots step.regime) := by
  obtain ⟨step⟩ := laws.solves H idx reg
  exact ⟨step, ⟨H.implicit idx H.solverReady reg step⟩⟩

#print axioms ScheduledPreparedChain.ready
#print axioms ScheduledPreparedRawStack.ready
#print axioms Route.ScheduledPreparedFormationKeepsChartOn.formation
#print axioms Route.ScheduledPreparedRouteLaws.historyStep

end Hilbert16.CleanRoom
