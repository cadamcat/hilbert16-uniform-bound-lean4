import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.CohortRoomRawEvaluation
import Hilbert16.ChartRoomContinuation.CohortTailCoverage
import Hilbert16.EliminationCenterPackages.Pending.PlannedStartRestrictionInstallation
import Hilbert16.LocalElimination.Source.AtomicFrameSeedContinuation
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.ChartFrameRawSource
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.FrameCohortEvaluations
import Hilbert16.RawPackets.Pending.FrameAtomFlagSeed
import Hilbert16.RawPackets.Pending.FrameBackgroundEvaluation
/-! # Preparing chart-cohort evaluations on the common selected tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.RawPacketCovers

/-- The selected cohort's actual member replies provide eventual raw
coverage of the original tests. Evaluate the original tests at the context
lifts, keeping the later restriction only as a coverage receipt.
Source: `03-separation.tex:91–112`, `04-calculus.tex:90–158,245–313`. -/
theorem AtomicFrameCohort.evaluations_of_selectedContexts
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {presentation : TerminalAtomicPresentation T}
    {H : AtomicFrameChart presentation} {X : AtomicFrameContext H}
    (P : AtomicFrameCohort X)
    (restrictions : PlannedResponseStartRestrictions X.packet.data)
    (R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point) {ι : Type}
    (family : ControlledPacketTests H.signature H.point (X.packet.data.plan R).working ι)
    (seed : ∀ i, PacketEvaluation X.packet.core (family.test i))
    (rooms : ∀ i, ChartTestRooms X.extension (family.test i))
    (background : ∀ i, ChartFrameBackgroundEvaluation X.extension X.packet.regular (seed i)) :
    ∀ c, ∃ evaluation : ∀ i, PacketEvaluation (P.member c).core (family.test i),
      (∀ i, ChartFrameBackgroundEvaluation X.extension X.packet.regular (evaluation i)) ∧
        ∀ i, (evaluation i).lift = (seed i).lift := by
  have cover : family.Covers (X.packet.data.plan R).comparisons := by
    rw [X.comparisons]
    simp [ControlledPacketTests.Covers]
  let admit := X.plannedAdmission R ι family rooms
  obtain ⟨start, anchor, cuts⟩ := restrictions R ι family cover admit (fun i => (seed i).flag)
  obtain ⟨_, _, _, members⟩ := P.response R ι family cover admit (fun i => (seed i).flag)
  intro c
  obtain ⟨lifted, _, _⟩ := members c
  have source : ChartFrameRawSource X.extension (P.member c).core :=
    (P.member_core c).symm ▸ P.rawSource c
  have frame := (P.member c).backgroundAtlas_frame.trans X.packet.backgroundAtlas_frame
  have evaluate (i : ι) : ∃ evaluation : PacketEvaluation (P.member c).core (family.test i),
      ChartFrameBackgroundEvaluation X.extension X.packet.regular evaluation ∧
        evaluation.lift = (seed i).lift := by
    let test := family.test i
    obtain ⟨threshold, coverage, ready⟩ :=
      chartRawCovered_of_exact_startEvaluation source (cuts i) (lifted i)
    obtain ⟨flag, keep⟩ := frameAtom_flagSeed_exists (P.member c) test (seed i).flag
    obtain ⟨raw⟩ := chartFrameRawSource_rawEvaluation_on_rooms source X.packet.regular frame
      flag (fun _ => some test.path) threshold coverage ready (background i).1
    obtain ⟨ev, lift, bg⟩ := frameBackgroundEvaluation_exists X.extension X.packet.regular
      frame test (background i).1 (flag.extend raw)
    exact ⟨ev, bg, lift.trans keep⟩
  choose ev bg lift using evaluate
  exact ⟨ev, bg, lift⟩

#print axioms AtomicFrameCohort.evaluations_of_selectedContexts

end Hilbert16.RawPackets
