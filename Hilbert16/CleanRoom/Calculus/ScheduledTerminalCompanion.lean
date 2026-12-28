import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.CertifiedWordData
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.FinitePreparedLeavesCut
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSharedReference
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalEdge
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalFit
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalSampler
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Separation.SuccessorFamilies
/-! # Placing a word on the calibrated sample

Read the companion at the sample's actual earlier admission.
Its recorded evaluation has the same lifts as the root, and the
strip, controls, and terminal comparison use exactly these tests.
Source: `03-separation.tex:91–112,142–172,1335–1354`,
`04-calculus.tex:34–77,223–241,356–402,505–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route.FittedTerminalMember

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K T : PacketCore Tag F n b} {V : ServedChart K}
  {R W : PacketRequest m n k b} {reserve : ℝ} {leaves other : Set (Space m)} {area : Set (ComplexSpace n)}

private theorem fromSameTests {D : PacketData C} {E : PacketData T}
    {U : ServedChart C} {Z : ServedChart T} {g h : PacketRequest m n k b → ℝ}
    {S : ControlledHistoryFamily D R} {A : ControlledHistoryFamily E W}
    (frame : Z.chart = U.chart) (marks : Z.mark = U.mark) (request : W = R) (tests : HEq A.family S.family)
    (ready : TerminalStripAt U area g S) (exact : A.Exact) (held : E.uniform_forward_anchors.certified W A)
    (tracked : WindowTrackedFamily Z area h A.family A.evaluation) :
    TerminalStripAt Z area h A ∧ FamilyFollows A S := by
  subst W
  have eq := eq_of_heq tests
  obtain ⟨O, box, strip, within⟩ := ready.strip
  have read : WindowTrackedPath Z area A.family O box := sharedWindowPath frame rfl tests strip
  refine ⟨⟨exact, held, ?_, tracked, O, box, read, within⟩, fun q => ?_, fun q => ?_,
    fun _ _ _ bounded => ?_, fun q => ?_⟩
  · rw [eq]
    exact ready.clock
  · rw [eq]
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  · rw [tracked.lifts q, ready.tracked.lifts q, eq, marks]
  · rwa [eq]
  · rw [eq]

private theorem alignRate {U : ServedChart T} {g : PacketRequest m n k b → ℝ}
    {P : ScheduledScalarData U.carrier T g} {a : P.Answer} {r r' : ℝ}
    (Q : ScheduledWindowCohort P area a r) (same : r = r') :
    ∃ B : ScheduledWindowCohort P area a r', B.family = Q.family := by
  subst r'
  exact ⟨Q, rfl⟩

set_option maxHeartbeats 3700000 in
theorem follow (M : FittedTerminalMember V C W reserve leaves area)
    (N : FittedTerminalMember V T W reserve other area)
    {S : ControlledHistoryFamily M.datum (M.scalar.working M.seed)} (ready : M.Admitted S) :
    ∃ A : ControlledHistoryFamily N.datum (N.scalar.working N.seed), FamilyFollows A S ∧
      ∀ ell ∈ other, TerminalLeafPlacementAtWorkingCut A ell N.lag := by
  obtain ⟨⟨Q, same⟩, state⟩ := ready
  have frame := N.frame.trans M.frame.symm
  have marks := N.marks.trans M.marks.symm
  have request := N.common.trans M.common.symm
  obtain ⟨Y, matched⟩ := Q.companion N.scalar N.seed frame marks (N.power.trans M.power.symm)
    request (N.distance.trans M.distance.symm)
  obtain ⟨B, testB⟩ := alignRate Y (M.rate.trans N.rate.symm)
  obtain ⟨history, states, certified⟩ := N.register B
  let A := B.select history states
  have equal : HEq A.family S.family := (heq_of_eq testB).trans (matched.trans (heq_of_eq same))
  obtain ⟨paid, follows⟩ := fromSameTests (A := A) frame marks request equal state
    (B.exact_select history states) certified B.tracked
  exact ⟨A, follows, N.placed A paid⟩

#print axioms follow

end Hilbert16.CleanRoom.Route.FittedTerminalMember
