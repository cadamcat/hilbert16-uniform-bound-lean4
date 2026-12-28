import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularNestedWindowRays
import Hilbert16.CleanRoom.Calculus.AngularPreparedGoodSuccessor
import Hilbert16.CleanRoom.Calculus.AngularSelectedWindowAngles
import Hilbert16.CleanRoom.Calculus.AngularSelectedWindowPhase
import Hilbert16.CleanRoom.Calculus.GraphLogPhase
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.SuccessorDelaysTail
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedInside
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawLaterBands
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawWidePhase
import Hilbert16.RequestRooms.AngularRooms
/-! # Phase control at the scheduled admission

The rate and gap subfamily suffices for the horizontal phase.
Its actual strip and fixed contours survive the later cut.
Source: `02-flags.tex:581–630`; `03-separation.tex:91–112,142–147`;
`04-calculus.tex:42–77,223–241,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.Separation
open Hilbert16.CleanRoom.RateFamily
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 4200000 in
/-- Use the scheduled strip at the prescribed vector, keeping every
previously chosen contour on this cofinal tail. -/
theorem ScheduledScalarData.nestedWindow
    (P : ScheduledScalarData V.carrier C growth) (a : P.Answer)
    (word : [] ∈ (P.working a).derivatives)
    {A : ControlledPacketTests F b R ℕ} {E : ∀ i, PacketFlagEvaluation C (A.test i)}
    {O : StripTests n b ℕ} {box : Set (ComplexSpace n)} (T : WindowTrackedPath V near A O box)
    (forward : A.UniformClockFreeThresholds) (far : Tendsto (fun i => (A.test i).workingAnchor) atTop atTop)
    (lifts : ∀ i, (E i).lift = V.mark (A.test i).path.freeLog)
    (closedBefore : ∀ i j : Fin m, i ≤ j → j ∈ R.retainedJoins → i ∈ R.retainedJoins)
    (angle : Fin m → ℝ) (angle0 : ∀ j, 0 < angle j)
    (held : ∀ i j, j ∈ R.retainedJoins → angle j = (A.test i).geometry.epsilon j)
    {history weight power : ℝ} (history0 : 0 ≤ history) (low : 2 < power) (high : power ≤ V.power)
    (smaller : ∀ i j, j ∉ R.retainedJoins → 2 * angle j ≤ (A.test i).geometry.epsilon j)
    (side : ∀ i, (A.test i).geometry.sideWeight + 1 ≤ weight)
    (powers : ∀ i, power ≤ (A.test i).geometry.sidePower)
    (serve : WindowRaySamplesAtAngles V near (P.admission a) angle history weight A O box) :
    let W := P.admission a
    ∃ (N : ℕ) (B : ControlledPacketTests F b W ℕ) (seed : ∀ i, PacketFlagEvaluation C (B.test i)),
      LaterWindowAtSelectedContours V near (O.reindex fun q => q + N) box R.retainedJoins
        (A.reindex fun q => q + N) (fun i => E (i + N)) (history + 2 * W.backstep + 3) power B seed ∧
      (∀ i sign j, ((B.test i).geometry.room sign j).domain ⊆ ((A.test (i + N)).geometry.room sign j).domain) ∧
      ∀ i, (B.test i).geometry.epsilon = angle ∧ (B.test i).geometry.sideWeight = weight := by
  dsimp only
  let W := P.admission a
  obtain ⟨N, B, seed, tests, tracked, angular, rates, taylor, rooms, collars, geometry⟩ :=
    T.exists_nested_retained_tail_at_vector history0 angle angle0 serve forward far E lifts low.le high closedBefore
      held smaller side powers 0
  have samePath (i : ℕ) : (B.test i).path = (A.test (i + N)).path := (geometry i).1
  have powerB (i : ℕ) : (B.test i).geometry.sidePower = power := (geometry i).2.2.1
  let cut := refines_replyReference (P.working a) (P.reserve_nonnegative a)
  let flags (i : ℕ) := weakenFlag (seed i) cut
  have marks (i : ℕ) : (flags i).lift = V.mark (B.test i).path.freeLog := by
    change (seed i).lift = _
    rw [tests.lifts, samePath]
    exact lifts _
  have trackRates : WindowTrackedPath V near (rateFamily B) (O.reindex fun i => i + N) box :=
    tracked.of_later (fun _ => rfl) tracked.ordinary (fun _ => le_rfl)
  obtain ⟨evaluation, response, _, _, _⟩ :=
    P.trackedReply a trackRates angular taylor low high powerB flags marks
  obtain ⟨c, _, phaseRead⟩ := graph_horizontal_phase_on_served_bands response word
  obtain ⟨U, small⟩ := eventually_atTop.mp
    (B.geometry_error.tends_zero.eventually (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)))
  let far := RateThreshold.mk (response.threshold.comparisons ++ (orderedLogs m).comparisons)
  have common : CommonFar B far :=
    (RateFamily.rates (A := B) response.threshold_expressions).append (orderedLogs_common B)
  have phase (i : ℕ) (sign : Bool) (j : Fin m) (z : ℂ)
      (here : z ∈ ((B.test i).geometry.room sign j).belowSide)
      (past : (B.test i).workingAnchor - (P.working a).backstep < z.re)
      (late : U ≤ z.re) (ready : far.Ready (B.test i).path z.re) :
      |fderiv ℝ (fun w => (((B.test i).geometry.determination sign j).logarithm j w).im) z 1| ≤
        Real.exp (c * (B.test i).path.referenceLog j z.re) := by
    obtain ⟨readyD, ordered⟩ := (RateThreshold.ready_append response.threshold (orderedLogs m)).mp ready
    have old : (B.test i).workingAnchor - W.backstep ≤ z.re :=
      (sub_le_sub_left (le_add_of_nonneg_right (P.reserve_nonnegative a)) _).trans past.le
    exact phaseRead i sign j z ⟨⟨past, here.1.2⟩, here.2⟩ ⟨past.le, readyD⟩
      ((B.geometry_error_bound i z.re old).trans (small z.re late)) (fun l le => orderedLogs_le ordered le)
  have nextForward := uniformForward_onPath (uniformClockFree_tail forward (fun i => Nat.le_add_right i N)) rates
    samePath tests.starts
  obtain ⟨M, B', seed', later, recutRooms, recut⟩ := laterWindowAtSelectedContours_of_phaseRead
    tests tracked angular taylor rates nextForward samePath powerB collars
    ⟨c, U, far, common, fun i sign j z here past late ready =>
      phase i sign j z here (by linarith [(P.working a).backstep_positive]) late ready⟩
  have indices : (fun q : ℕ => q + M + N) = fun q => q + (M + N) := funext fun _ => Nat.add_assoc _ _ _
  have delay : max (0 : ℝ) 0 + history + W.backstep + 3 + W.backstep = history + 2 * W.backstep + 3 := by
    rw [max_self]
    ring
  refine ⟨M + N, B', seed', ?_, fun i sign j => ?_, fun i => ⟨(recut i).1.trans (geometry (i + M)).2.2.2.1,
    (recut i).2.trans (geometry (i + M)).2.2.2.2⟩⟩
  · let atResult (index : ℕ → ℕ) (lag : ℝ) :=
      LaterWindowAtSelectedContours V near (O.reindex index) box R.retainedJoins
        (A.reindex index) (fun i => E (index i)) lag power B' seed'
    change atResult (fun q => q + (M + N)) (history + 2 * W.backstep + 3)
    rw [← indices, ← delay]
    exact later
  · rw [← Nat.add_assoc]
    exact (recutRooms i sign j).trans (rooms (i + M) sign j)

#print axioms ScheduledScalarData.nestedWindow

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
