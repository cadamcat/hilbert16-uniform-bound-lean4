import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AimedFamily
import Hilbert16.CleanRoom.Calculus.AimedProfiles
import Hilbert16.CleanRoom.Calculus.PreparedWindowTracking
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedAims
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorPlan
import Hilbert16.CleanRoom.Calculus.ScheduledDirectAims
import Hilbert16.CleanRoom.Calculus.ScheduledDirectPlan
import Hilbert16.CleanRoom.Calculus.ScheduledDirectState
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartHistories
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.OneRateLayers.PathSupply.Continuation
/-! # The tracked path supply of a scheduled window

The selected real targets have exactly the anchor inputs and lifts of
their aimed strips. Each member of a recorded family gives a state of
this supply, including the families on smaller ordinary neighborhoods.
Source: `03-separation.tex:91–147,191–205,1131–1166,1335–1354`,
`04-calculus.tex:34–77,199–241,704–817,927–939,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {P : ScheduledScalarData V.carrier C growth}

def DirectWindowState.Continues (P : ScheduledScalarData V.carrier C growth) (near : Set (ComplexSpace n)) : Prop :=
  ∀ (h : DirectWindowState near P) R, LaterRequestExtension h.state.request R → HeldDemandsKept h.state.request R →
    ∃ t : DirectWindowState near P, PathContinuationBase h.state R t.state ∧
      (∀ sign j, j ∈ h.state.request.retainedJoins → j.val + 1 < m →
        ∀ z ∈ ((t.state.family.test ()).geometry.room sign j).collar,
          ((h.state.family.test ()).geometry.room sign j).start < z.re →
          z ∈ ((h.state.family.test ()).geometry.room sign j).collar) ∧
      R.collarWindowConstant ≤ t.state.request.collarWindowConstant

namespace DirectWindowPlan

variable (B : DirectWindowPlan P near) (advance : DirectWindowState.Continues P near)

set_option maxHeartbeats 2800000 in
theorem through (R : PacketRequest m n k b) (T : PacketTargets C (P.working (B.first R))) :
    ∃ (I : IndependentAnchorTests T []) (D : DifferentiatedPacketBounds I.family I.evaluation)
      (h : ℕ → DirectWindowState near P), ∀ q, (h q).state = polynomialAnchorState I D q := by
  let a := B.first R
  let before : PacketTargets C (P.admission a) := { T with }
  obtain ⟨index, strict, ⟨X⟩⟩ :=
    exists_testsAtTargets (R := P.admission a) B.service B.regime (B.within R) (B.below a) before
  obtain ⟨Q, family, lifts, far, names, cover⟩ := P.aimedCohort a X
  have input (q : ℕ) : (Q.family.test q).input (Q.family.test q).workingAnchor =
      fun j => (T.point (index q) j : ℂ) := by
    rw [family]
    change (X.family.test q).input (X.family.test q).workingAnchor = _
    have value := X.input (fun q l => T.flag.positive _ _) q
    have time : X.time q = (X.family.test q).workingAnchor := by rw [X.working q]; exact add_zero _
    rwa [time, T.point_eq] at value
  let I : IndependentAnchorTests T [] :=
    { subsequence := index
      strictMono := strict
      family := Q.family
      evaluation := Q.evaluation
      comparisons := fun _ h => (List.not_mem_nil h).elim
      coverage := ⟨far, names, cover⟩
      anchor_input := input
      anchor_room := fun q sign => (Q.family.test q).root_ray_of_anchor_le _ T.firstBand_zero sign le_rfl
      anchor_lift := fun q sign => by rw [lifts q]; exact X.target_lift q sign _ T.firstBand_zero
      anchors_far := by rw [family]; exact X.anchors_far
      threshold_clockFree := by rw [family]; exact X.clock_free }
  exact ⟨I, Q.bounds, DirectWindowState.ofCohort Q, fun _ => rfl⟩

def states : PolynomialHistoryStates B.firstPlan growth where
  History := DirectWindowState near P
  state := DirectWindowState.state
  planned_joins := B.joins
  next := advance
  through := B.through
  state_growth := fun h => h.held.labels

abbrev supply := (B.states advance).availability

def certified (R : PacketRequest m n k b) (A : SelectedHistoryFamily (B.supply advance) 2 R) : Prop :=
  ∃ a : P.Answer, P.working a = R ∧ WindowTrackedFamily V near growth A.family A.evaluation

theorem records {area : Set (ComplexSpace n)} (sub : area ⊆ near) (a : P.Answer) :
    ScheduledWindowRecording P area a (B.certified advance (P.working a)) := by
  intro Q
  have held := Q.tracked.mono sub
  let h (q : ℕ) : DirectWindowState near P :=
    ⟨a, _, _, Q.bounds.reindex (fun _ : Unit => q), (held.member q).members⟩
  exact ⟨h, fun _ => rfl, a, rfl, held⟩

theorem aims : P.windowReading.Aims V near growth (B.supply advance) :=
  P.recordedAims fun _ Q => ⟨DirectWindowState.ofCohort Q, fun _ => rfl⟩

#print axioms through
#print axioms states
#print axioms records
#print axioms aims

end DirectWindowPlan

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
