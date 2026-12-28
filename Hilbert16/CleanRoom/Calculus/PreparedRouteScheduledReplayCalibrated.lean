import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayInventory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTail
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleEquation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseRetain
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.BlockLiteralFactors
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # Taylor replay through a corrected position and a retested chart -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledCalibratedInput

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.EliminationCharts

variable {U : ScheduledPreparedEndpoint source} {w : Fin (U.d+1)} {C : U.Correction}
  {p : ScheduledPreparedRetention C.result D} {t : ℕ → ℕ} {compare : Fin (U.d+1) → Prop}
  (same : p.SameStage t compare) (pass : p.Passive) (uncut : U.NoCut) (refined : D.NoCut)
  {ν : FlagExponent D.m} {r : Space D.n → ℝ}
  (A₀ : ScheduledCalibratedInput D (p.slot w) ν r)

def original : ScheduledTransverseInput U A₀.result w (0 + (D.n - U.n)) :=
  ScheduledTransverseInput.before_correction C uncut
    (ScheduledTransverseInput.retain p same pass (C.uncut uncut) refined A₀.openInput)

theorem power (γ : Space U.m)
    (old : exponentOfCoordinates D.m (extendScaleCoefficient p.node γ) < 0 →
      D.SourceModerate (-(extendScaleCoefficient p.node γ)) (exponentCoordinates D.m ν)) :
    let X := original same pass uncut refined A₀
    exponentOfCoordinates A₀.result.m (extendScaleCoefficient X.node γ) < 0 →
    A₀.result.SourceModerate (-(extendScaleCoefficient X.node γ))
      (exponentCoordinates A₀.result.m (raiseExponent A₀.openInput.node ν)) := by
  intro X
  erw [extendScaleCoefficient_comp p.node A₀.openInput.node X.node (fun _ => rfl) γ]
  exact fun h => A₀.openInput.moderate (old (A₀.openInput.negative h))

variable {q : ScheduledPreparedPosition source (E.n+E.k)}
  {i : Fin (q.before.d+1)} {change : q.before.Correction}
  {g : ScheduledPreparedRetention change.result D} {comp : Fin (q.before.d+1) → Prop}

/-- At the marked position, use a calibrated retest of the actual
corrected input to prepare the initial Taylor chart. The growth
hypothesis concerns only the negative powers of the suffix at the
retested position before adjoining the independent argument.
Source: `05-elimination.tex:233–245,254–281,307–337,387–400`. -/
theorem replay (laws : ScheduledPreparedRouteLaws source) (member : q ∈ E.path)
    (equation : singleEquation q.instruction i) (graph : E.GraphRecipe) (ok : E.NoCut)
    (pair : g.SameStage t comp) (passive : g.Passive)
    (Dgood : D.NoCut) (C₀ : ScheduledCalibratedInput D (g.slot i) ν r)
    {s : ℕ → ℕ} (hs : StrictMono s) (tick : change.index = q.index ∘ s)
    (moderate : ∀ γ ∈ ScheduledReplayTail.inventory E q q.before.m,
      exponentOfCoordinates D.m (extendScaleCoefficient g.node γ) < 0 →
        D.SourceModerate (-(extendScaleCoefficient g.node γ)) (exponentCoordinates D.m ν))
    (order target : ℕ) :
    let X := original (C := change) (w := i) pair passive (E.chain.earlier_uncut ok q member) Dgood C₀
    Nonempty (ScheduledComparedLift E C₀.result q X (raiseExponent C₀.openInput.node ν)
      (fun x => r (x ∘ C₀.openInput.indexEquiv)) (s ∘ t ∘ C₀.openInput.clock) order target) := by
  intro X
  let used := ScheduledReplayTail.inventory E q
  have solved : solveInstruction q.instruction := by
    obtain ⟨_, _, _, eq⟩ := equation
    rw [eq]
    exact True.intro
  have run := (ScheduledReplayTail.of_chain laws used E.chain graph ok).2 q member solved
    (ScheduledReplayTail.covers_inventory E q)
  have old := E.chain.earlier_uncut ok q member
  have clock : X.clock = q.index ∘ (s ∘ t ∘ C₀.openInput.clock) :=
    congrArg (· ∘ (t ∘ C₀.openInput.clock)) tick
  exact run.lift laws equation old (ScheduledReplayTail.finite_inventory E q) X C₀.positive
    (fun γ h => power (C := change) (w := i) pair passive old Dgood C₀ γ (moderate γ h))
    C₀.form C₀.calibrated (hs.comp (pair.strict.comp C₀.openInput.strict)) clock order target

#print axioms original
#print axioms power
#print axioms replay

end Hilbert16.CleanRoom.Route.ScheduledCalibratedInput
