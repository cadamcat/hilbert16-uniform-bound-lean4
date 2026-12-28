import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ControlledPacketStartRestriction
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.EvaluationRestriction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.DeterminationSampleValues
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.FrameEvaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.NestedChartFamily
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.PathRetagging
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.RawPackets.Pending.JointChartFramePacket.ChartRawCoveredRestriction
import Hilbert16.RawPackets.Pending.JointChartFramePacket.ChartStartRestrictionGeometry
/-! # Chart continuation with retained evaluations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.RawPackets

open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
  {V : Set (Space k)}

/-- On the fixed chart path, later orders have the same ordinary and free
functions. The existing contours admit the nested continuation construction.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:34–77,108–122. -/
def ChartFrameRetainedState {P : ChartFramePacket A word E V} (s : PacketPathState P.core) : Prop :=
  let t := s.family.test ()
  ChartTestRooms E t ∧ (∀ j, t.geometry.epsilon j ≤ 1 / 2) ∧
    ∃ X : ChartPathContext E t.path t.ordinary.value, ∀ sign j,
      t.geometry.determination sign j =
        chartDetermination E t.path t.ordinary.value X.region X.region_open X.analytic

/-- Continue the evaluated chart state on nested bands of the same complete
path. The raw atlas serves the new request at the original band tags, and
the retained joins keep their good contours and collars.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:34–77,108–122. -/
theorem chartFramePacket_retainedState_continue_nested (P : ChartFramePacket A word E V)
    (representations : ∀ sign α,
      let g := P.core.raw sign α
      ∀ (tag : FlagLift F) (r : g.Representative), ∃ rep : g.Representative,
        g.tag rep = tag ∧ g.domain rep = g.domain r ∧ g.value rep = g.value r)
    (s : PacketPathState P.core) (selected : ChartFrameRetainedState (P := P) s)
    (R : PacketRequest m n k b) (later : LaterRequestExtension s.request R) :
    ∃ s' : PacketPathState P.core,
      ChartFrameRetainedState (P := P) s' ∧ PathContinuation s R s' ∧
      s'.request = (P.data.plan R).working := by
  classical
  let t := s.family.test ()
  obtain ⟨oldRooms, oldHalf, oldContext, oldDet⟩ := selected
  let W := (P.data.plan R).working
  have fitLater : LaterRequestExtension s.request W := by
    obtain ⟨joins, epsilon, normalizations⟩ := P.plan_joinControls R
    refine ⟨later.1.trans (P.data.plan R).refines, ?_, ?_,
      (P.data.plan R).safe_interval.trans later.2.2.2.1,
      later.2.2.2.2.1.trans (P.data.plan R).collar_window, ?_,
      fun t ht hj => later.2.2.2.2.2.2 t ((P.plan_items R).1 t ht) hj⟩
    · intro j hj
      rw [epsilon j (later.1.2.1 hj)]
      exact later.2.1 j hj
    · intro p hp
      exact (P.data.plan R).buffer_requests p (later.2.2.1 p hp)
    · intro r member absent j hj l hlj
      by_cases old : r ∈ R.normalizations
      · exact later.2.2.2.2.2.1 r old absent j hj l hlj
      · exact normalizations r member old j (later.1.2.1 hj) l hlj
  obtain ⟨next, family, tests, rooms, path, value, anchor, half, context, nested, region, contours, collars⟩ :=
    exists_nestedChartFamily t (s.family.free_rules ()) oldRooms oldHalf oldContext oldDet fitLater
  have testEq (q : Unit) : family.test q = next := congrFun tests q
  obtain ⟨threshold, comparisons, covered⟩ := P.family_coverage R family
    (fun q => by rw [testEq q]; exact rooms)
  have readyEventually : ∀ᶠ u in atTop, threshold.Ready next.path u := by
    have finite : {e | e ∈ threshold.comparisons}.Finite := threshold.comparisons.finite_toSet
    have ready := (Filter.eventually_all_finite finite).2 (fun e he => by
      have diverges : Tendsto (e.1.eval next.path) atTop atTop := by
        rcases comparisons e he with ⟨j, log⟩ | ⟨i, j, less, gap⟩
        · rw [log]; exact next.geometry.reference_diverges j
        · rw [gap]
          refine (next.geometry.gap_diverges i j less).congr fun u => ?_
          simp only [RateExpression.eval]
          ring
      exact diverges.eventually_ge_atTop e.2)
    exact ready.mono fun u hu e he => hu e he
  obtain ⟨S, readyAt⟩ := eventually_atTop.1 readyEventually
  let start := max next.geometry.commonStart S + 1
  let anchor' := start + W.backstep
  have afterGeom : next.geometry.commonStart ≤ start :=
    (le_max_left _ _).trans (by dsimp [start]; linarith)
  have afterReady : S ≤ start := (le_max_right _ _).trans (by dsimp [start]; linarith)
  obtain ⟨restricted⟩ := controlledPacket_startRestriction_exists family
    (fun _ : Unit => start) (fun _ : Unit => anchor')
    (fun q => by rw [testEq q]; exact afterGeom)
    (fun q => by
      rw [testEq q]
      have h := afterGeom
      rw [next.geometry_backstep] at h
      dsimp [anchor']
      linarith)
    (fun _ => by dsimp [anchor']; ring)
  let U := restricted.family
  let u := U.test ()
  have cut : PacketTestStartRestriction next u start anchor' := by
    simpa only [testEq ()] using restricted.tests ()
  have samePath : u.path = t.path := cut.path.trans path
  have sameValue : u.ordinary.value = t.ordinary.value :=
    (congrArg OrdinaryTest.value cut.ordinary).trans value
  have inside (sign : Bool) (j : Fin m) :
      (u.geometry.room sign j).domain ⊆ (next.geometry.room sign j).domain := by
    rw [cut.domains sign j]
    exact inter_subset_left
  have insideOld (sign : Bool) (j : Fin m) :
      (u.geometry.room sign j).domain ⊆ (t.geometry.room sign j).domain :=
    (inside sign j).trans (nested sign j)
  obtain ⟨roomsU, contextU⟩ :=
    chartRooms_context_of_startRestriction next u start anchor' cut afterGeom rooms context
  have rawCovered : ChartRawCovered P.core.toPacketAtlas u threshold :=
    chartRawCovered_of_rooms_subset P.core.toPacketAtlas next u cut.path
      (congrArg OrdinaryTest.value cut.ordinary) cut.ownerRegion_subset
      (by
        rw [cut.anchor]
        exact sub_le_iff_le_add.mp (next.geometry_backstep.symm.trans_le afterGeom)) threshold (by
        rw [← testEq ()]
        exact covered ())
  have readyU (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (u.geometry.room sign j).domain) :
      threshold.Ready u.path z.re := by
    rw [cut.domains sign j] at hz
    rw [cut.path]
    exact readyAt z.re (afterReady.trans hz.2.le)
  have rangeU (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (u.geometry.room sign j).domain) :
      u.ordinary.value z ∈ E.domain ∧ ChartLogRegion u.path j z := by
    rw [cut.path, cut.ordinary]
    exact region sign j z (inside sign j hz)
  obtain ⟨base, _, _, _, _, baseBackgrounds⟩ :=
    chartFramePacket_evaluation P u (U.free_rules ()) roomsU
      (fun sign j z hz => (rangeU sign j z hz).1)
      (fun sign j z hz => (rangeU sign j z hz).2) threshold rawCovered readyU
  have input : u.input = t.input := by
    unfold PacketTest.input
    rw [samePath, sameValue]
  have backgrounds (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (u.geometry.room sign j).domain) :
      (u.geometry.determination sign j).background z =
        (t.geometry.determination sign j).background z := by
    funext l
    rw [roomsU.1 sign j z hz l, oldRooms.1 sign j z (insideOld sign j hz) l, sameValue]
  have logarithms (sign : Bool) (j l : Fin m) (z : ℂ)
      (hz : z ∈ (u.geometry.room sign j).domain) :
      (u.geometry.determination sign j).logarithm l z =
        (t.geometry.determination sign j).logarithm l z :=
    sameFreeLog_determination_values_at t.path u.path (congrArg FreePath.freeLog samePath)
      (t.geometry.determination sign j) (u.geometry.determination sign j) z
      (t.geometry.domain_inside sign j (insideOld sign j hz))
      (u.geometry.domain_inside sign j hz) (backgrounds sign j z hz) l
  let flag := ControlledResponse.restrictPacketFlagEvaluation (s.evaluation ()).flag input
    insideOld (fun sign j l z hz => congrFun (backgrounds sign j z hz) l) logarithms
  let ev (q : Unit) : PacketEvaluation P.core (U.test q) :=
    match q with
    | () => chartFramePacket_evaluation_with_flag P representations base flag (s.evaluation ()).terminalLift
  have evBackgrounds (q : Unit) : ChartFrameBackgroundEvaluation E P.regular (ev q) := by
    cases q
    exact baseBackgrounds
  have covers : U.Covers (P.data.plan R).comparisons := by
    simp [ControlledPacketTests.Covers, P.comparisons]
  obtain ⟨bounded, ⟨bounds⟩, tags, _⟩ :=
    P.chart_bounds R Unit U covers (fun q => by cases q; exact roomsU) ev evBackgrounds
  let nextState : PacketPathState P.core := ⟨W, U, bounded, bounds⟩
  refine ⟨nextState, ⟨roomsU, ?_, contextU⟩,
    ⟨⟨(P.data.plan R).refines, fitLater, (P.plan_joinControls R).1, ?_, ?_, tags (), ?_⟩, ?_,
      (P.data.plan R).collar_window⟩, rfl⟩
  · intro j
    change u.geometry.epsilon j ≤ 1 / 2
    rw [cut.epsilon]
    exact half j
  · change SamePacketPath t u
    unfold SamePacketPath
    rw [samePath]
    exact ⟨rfl, rfl, rfl, rfl, rfl, sameValue.symm⟩
  · change t.workingAnchor ≤ u.workingAnchor
    rw [cut.anchor]
    apply anchor.trans
    have h := afterGeom
    rw [next.geometry_backstep] at h
    dsimp [anchor']
    linarith
  · intro sign j hj
    change u.geometry.epsilon j = t.geometry.epsilon j ∧
      ∀ x, (u.geometry.room sign j).start < x → (t.geometry.room sign j).start < x →
        (u.geometry.room sign j).good x = (t.geometry.room sign j).good x
    refine ⟨(congrFun cut.epsilon j).trans (contours sign j hj).1, fun x hx _ => ?_⟩
    rw [(cut.rooms sign j).2.1]
    rw [u.geometry.common_start sign j, cut.start] at hx
    exact (contours sign j hj).2 x (by
      rw [next.geometry.common_start sign j]
      exact afterGeom.trans_lt hx)
  · intro sign j hj z hz _
    change z ∈ (u.geometry.room sign j).collar at hz
    rw [cut.collars sign j] at hz
    exact collars sign j hj hz.1

#print axioms chartFramePacket_retainedState_continue_nested

end Hilbert16.InversePackets.DatumEstimates
