import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMarkedCarriage
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartRebase
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # The common calibrated reference for two scheduled words

Use the identical controlled tests at admission. Reading the
same working cut keeps the entire test family, including the
marked paths, contours and ordinary values.
Source: `03-separation.tex:91–112,142–172,1335–1354`,
`04-calculus.tex:34–77,223–241,356–402,505–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C T : PacketCore Tag F n b} {V : ServedChart C} {U : ServedChart T} {area : Set (ComplexSpace n)}
  {g h : PacketRequest m n k b → ℝ} {R W : PacketRequest m n k b} {rate : ℝ}

theorem sharedWindowPath {A : ControlledPacketTests F b R ℕ} {B : ControlledPacketTests F b W ℕ}
    (frame : U.chart = V.chart) (same : W = R) (tests : HEq B A)
    {O : StripTests n b ℕ} {box : Set (ComplexSpace n)} (tracked : WindowTrackedPath V area A O box) :
    WindowTrackedPath U area B O box := by
  subst W
  cases tests
  have refs : FrameReferences U.chart A := by rw [frame]; exact tracked.references
  exact ⟨⟨tracked.whole, refs, tracked.compact, tracked.inside, tracked.range,
    tracked.slow, tracked.ordinary, tracked.started⟩, tracked.explicit⟩

private structure CommonReference (V : ServedChart C) (area : Set (ComplexSpace n))
    (rate : ℝ) (A : ControlledPacketTests F b R ℕ) : Prop where
  strips : ∃ O box, WindowTrackedPath V area A O box
  angular : A.InAngularRooms
  carried : V.carrier.Carries A
  flags : ∃ E : ∀ i, PacketFlagEvaluation C (A.test i), ∀ i, (E i).lift = V.mark (A.test i).path.freeLog
  power : ∃ p, 2 < p ∧ p ≤ V.power ∧ ∀ i, (A.test i).geometry.sidePower = p
  forward : A.UniformClockFreeThresholds
  clock_split : ∀ e ∈ A.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor
  anchors_far : Tendsto (fun q => (A.test q).workingAnchor) atTop atTop
  rate_bound : ∀ q j u, (A.test q).geometry.commonStart < u →
    (A.test q).path.referenceLog j u ≤ rate * (A.test q).path.rate j u

private theorem transferReference
    {s t : ℝ} {s0 : 0 ≤ s} {t0 : 0 ≤ t}
    (same : W = R) (distance : t = s)
    (A : ControlledPacketTests F b (replyReferenceRequest R s s0) ℕ)
    (ready : CommonReference U area rate A) :
    ∃ B : ControlledPacketTests F b (replyReferenceRequest W t t0) ℕ,
      CommonReference U area rate B ∧
        HEq (B.weaken (refines_replyReference W t0) rfl) (A.weaken (refines_replyReference R s0) rfl) := by
  subst W t
  exact ⟨A, ready, HEq.rfl⟩

set_option maxHeartbeats 3200000 in
theorem ScheduledWindowCohort.companion
    {P : ScheduledScalarData V.carrier C g} {a : P.Answer}
    (Q : ScheduledWindowCohort P area a rate)
    (B : ScheduledScalarData U.carrier T h) (x : B.Answer)
    (frame : U.chart = V.chart) (marks : U.mark = V.mark) (power : U.power = V.power)
    (same : B.working x = P.working a) (distance : B.reserve x = P.reserve a) :
    ∃ Y : ScheduledWindowCohort B area x rate, HEq Y.family Q.family := by
  have ready : CommonReference U area rate Q.reference := by
    obtain ⟨O, box, tracked⟩ := Q.strips
    have strip : WindowTrackedPath U area Q.reference O box := sharedWindowPath frame rfl HEq.rfl tracked
    have bg : C.background = T.background :=
      V.background.symm.trans ((congrArg PacketCore.background frame.symm).trans U.background)
    have logs : C.logarithm = T.logarithm :=
      V.logarithm.symm.trans ((congrArg PacketCore.logarithm frame.symm).trans U.logarithm)
    let flags i := PacketFlagEvaluation.onSameDetermination bg logs (Q.flags i)
    obtain ⟨p, low, high, powers⟩ := Q.tracked.power
    have higher : p ≤ U.power := high.trans_eq power.symm
    have carried : U.carrier.Carries Q.reference := U.carrier_carries.mpr
      ⟨strip.rulesTo, fun i => (powers i).trans_le higher, strip.references, Q.carried.taylor⟩
    exact ⟨⟨O, box, strip⟩, Q.angular, carried, ⟨flags, fun i => (Q.marks i).trans
      (congrFun marks.symm (Q.reference.test i).path.freeLog)⟩, ⟨p, low, higher, powers⟩,
      Q.forward, Q.clock_split, Q.anchors_far, Q.rate_bound⟩
  obtain ⟨A, paid, equal⟩ := transferReference (t0 := B.reserve_nonnegative x) same distance Q.reference ready
  obtain ⟨O, box, tracked⟩ := paid.strips
  obtain ⟨flags, lift⟩ := paid.flags
  obtain ⟨p, low, high, powers⟩ := paid.power
  let fit := refines_replyReference (B.working x) (B.reserve_nonnegative x)
  obtain ⟨E, bounds, reading, _, _⟩ := B.trackedReply x tracked paid.angular paid.carried.taylor low high powers
    (fun i => weakenFlag (flags i) fit) lift
  obtain ⟨controls⟩ := familyControls_of_angular reading.angular
  exact ⟨⟨A, paid.strips, paid.angular, paid.carried, flags, lift, E, bounds, reading, paid.forward, paid.clock_split,
    controls, paid.anchors_far, paid.rate_bound⟩, equal⟩

#print axioms sharedWindowPath
#print axioms ScheduledWindowCohort.companion

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
