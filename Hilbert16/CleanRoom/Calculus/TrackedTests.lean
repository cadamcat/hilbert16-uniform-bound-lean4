import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.RayAgreement
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.RequestRooms.AngularRooms
/-! # Tests which stay on their paths under later requests

A family of tests over explicit free paths, whose ordinary functions lie in a compact part of the neighbourhood of a
room service and whose real backgrounds are those of the chart, is served at every later request on the same path
objects. The join angles of the served family are the ceilings of the request, its side power is that of the chart, and
its determinations are the marks of the chart.
Source: `02-flags.tex:288–364,581–697`; `03-separation.tex:78–112,191–205`; `04-calculus.tex:34–77,223–241,663–694`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.RateFamilyPreparation
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {R W : PacketRequest m n k b} {ι κ : Type}

/-- Tests over whole free paths with the real backgrounds of the chart, with ordinary functions on one strip which
take values in a compact part of a neighbourhood and are slow after their starts.
Source: `02-flags.tex:288–364`; `03-separation.tex:78–112`; `04-calculus.tex:34–77,663–694,704–794`. -/
structure TrackedRays (V : ServedChart C) (near : Set (ComplexSpace n)) (A : ControlledPacketTests F b R ι)
    (O : StripTests n b ι) (box : Set (ComplexSpace n)) : Prop where
  whole : ∀ i, (A.test i).path.domain = univ
  references : FrameReferences V.chart A
  compact : IsCompact box
  inside : box ⊆ near
  range : ∀ i, MapsTo (O.value i) (interpolationStrip O.width) box
  slow : O.SlowAfter O.start
  ordinary : ∀ i, (A.test i).ordinary = O.test R.jetOrder i
  started : ∀ i, O.start i ≤ (A.test i).workingAnchor - R.backstep

/-- Tracked tests over free paths which follow the explicit rules on the whole worked range.
Source: `02-flags.tex:288–364`; `03-separation.tex:78–112`; `04-calculus.tex:34–77,663–694,704–794`. -/
structure Tracked (V : ServedChart C) (near : Set (ComplexSpace n)) (A : ControlledPacketTests F b R ι)
    (O : StripTests n b ι) (box : Set (ComplexSpace n)) : Prop extends TrackedRays V near A O box where
  explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep)

variable {V : ServedChart C} {near : Set (ComplexSpace n)} {A : ControlledPacketTests F b R ι} {O : StripTests n b ι}
  {box : Set (ComplexSpace n)}

namespace TrackedRays

theorem reindex (T : TrackedRays V near A O box) (index : κ → ι) :
    TrackedRays V near (A.reindex index) (O.reindex index) box where
  whole a := T.whole (index a)
  references a := T.references (index a)
  compact := T.compact
  inside := T.inside
  range a := T.range (index a)
  slow := T.slow.reindex index
  ordinary a := T.ordinary (index a)
  started a := T.started (index a)

/-- Later tests of any request on the same paths with the same ordinary functions are tracked as well. -/
theorem of_later (T : TrackedRays V near A O box) {B : ControlledPacketTests F b W ι}
    (path : ∀ i, (B.test i).path = (A.test i).path) (ordinary : ∀ i, (B.test i).ordinary = O.test W.jetOrder i)
    (later : ∀ i, (A.test i).workingAnchor - R.backstep ≤ (B.test i).workingAnchor - W.backstep) :
    TrackedRays V near B O box where
  whole i := (path i).symm ▸ T.whole i
  references i t past := by
    have old := T.references i t ((later i).trans_lt past)
    unfold packetRealSourcePath at old ⊢
    rw [ordinary i, O.test_reference, path i]
    rwa [T.ordinary i, O.test_reference] at old
  compact := T.compact
  inside := T.inside
  range := T.range
  slow := T.slow
  ordinary := ordinary
  started i := (T.started i).trans (later i)

/-- The real input of a tracked test. -/
theorem source (T : TrackedRays V near A O box) (i : ι) (t : ℝ) :
    packetRealSourcePath (A.test i) t = freePathInput (A.test i).path (O.reference i) t := by
  unfold packetRealSourcePath freePathInput
  rw [T.ordinary i, O.test_reference]

/-- The free inputs stay in the free room of the chart. -/
theorem ray (T : TrackedRays V near A O box) (i : ι) {lower : ℝ} (late : (A.test i).workingAnchor - R.backstep ≤ lower) :
    FreeRay V.chart (A.test i).path lower := by
  intro t past
  have here := ((V.chart.real_domain_product _).mp (T.references i t (late.trans_lt past)).1).2
  simpa only [packetRealSourcePath, Fin.append_right] using here

end TrackedRays

namespace Tracked

theorem reindex (T : Tracked V near A O box) (index : κ → ι) :
    Tracked V near (A.reindex index) (O.reindex index) box :=
  { T.toTrackedRays.reindex index with explicit := fun a => T.explicit (index a) }

/-- Later tests of any request on the same paths with the same ordinary functions are tracked as well. -/
theorem of_later (T : Tracked V near A O box) {B : ControlledPacketTests F b W ι}
    (path : ∀ i, (B.test i).path = (A.test i).path) (ordinary : ∀ i, (B.test i).ordinary = O.test W.jetOrder i)
    (later : ∀ i, (A.test i).workingAnchor - R.backstep ≤ (B.test i).workingAnchor - W.backstep) :
    Tracked V near B O box :=
  { T.toTrackedRays.of_later path ordinary later with
    explicit := fun i => (path i).symm ▸ (T.explicit i).mono (later i) }

theorem tuned (T : Tracked V near A O box) (i : ι) : Blueprint.TunedFreeRules (A.test i).path := (T.explicit i).tuned

/-- The paths of tracked tests follow the explicit rules down to the cut. -/
theorem rulesTo (T : Tracked V near A O box) (i : ι) :
    ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R.backstep) :=
  (T.explicit i).rulesTo

end Tracked

set_option maxHeartbeats 1000000 in
/-- The rooms of a chart along far real rays, carried to other path objects with the same free logarithms, anchors and marks,
and with the same backgrounds after the starts of the rooms. The carried tests are tracked.
Source: `02-flags.tex:288–364,581–697`; `03-separation.tex:78–112`; `04-calculus.tex:34–77,223–241,663–694,795–855`. -/
theorem _root_.Hilbert16.CleanRoom.RoomRays.exists_trackedRays {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁}
    {A₁ : ControlledPacketTests F b₁ R₁ ι} {far : RateThreshold m} {gap : ℝ} (Y : RoomRays V.chart V.mark V.power W A₁ O far gap)
    (compact : IsCompact box) (inside : box ⊆ near) (range : ∀ i, MapsTo (O.value i) (interpolationStrip O.width) box)
    (slow : O.SlowAfter O.start) (point : κ → RealPoint V.chart A₁ O far gap)
    (Q : κ → FreePath F)
    (agrees : ∀ a, AgreesAfter (Y.actual.test (point a)).path (Q a) (Y.actual.test (point a)).geometry.commonStart)
    (start : ∀ a, (Q a).start ≤ (Y.actual.test (point a)).geometry.commonStart) (whole : ∀ a, (Q a).domain = univ) :
    ∃ (B : ControlledPacketTests F b W κ) (E : ∀ a, PacketFlagEvaluation C (B.test a)),
      TrackedRays V near B (O.reindex fun a => (point a).member) box ∧ B.InAngularRooms ∧
        Nonempty (OrdinaryTaylorControl B W.taylorOrder) ∧ CommonFar B B.threshold ∧
        ∀ a, (B.test a).path = Q a ∧
          (B.test a).geometry.commonStart = (Y.actual.test (point a)).geometry.commonStart ∧
          (B.test a).geometry.epsilon = W.maximumJoinEpsilon ∧ (B.test a).geometry.sidePower = V.power ∧
          (E a).lift = (Y.seed (point a)).lift := by
  let U := Y.actual.reindex point
  obtain ⟨B₀, tests, _⟩ := ControlledPacketTests.exists_onRays U Q agrees start whole
  obtain ⟨H, numerical, growth⟩ :=
    rateGapOrdinaryGrowth_of_first_vertical B₀ (firstVerticalComparison_of_derivativeTaylor B₀)
  let B := rateGapInput B₀ H numerical growth
  have test (a : κ) : B.test a = (U.test a).onRay (agrees a) (start a) (whole a) := tests a
  let E (a : κ) : PacketFlagEvaluation C (B.test a) := (test a).symm ▸
    Seed.onFrame V.background.symm V.logarithm.symm
      ((Y.seed (point a)).onRay (agrees a) (start a) (whole a)) ((Y.seed (point a)).lift true V.chart.firstBand)
  have lifts (a : κ) : (E a).lift = (Y.seed (point a)).lift := by
    have move : ∀ {T₁ T₂ : PacketTest F n b W} (same : T₁ = T₂) (e : PacketFlagEvaluation C T₁),
        (same ▸ e : PacketFlagEvaluation C T₂).lift = e.lift := by
      rintro _ _ rfl _
      rfl
    exact move (test a).symm _
  have cuts (a : κ) : (B.test a).workingAnchor - W.backstep = (U.test a).geometry.commonStart := by
    rw [test a]
    exact (U.test a).geometry_backstep.symm
  refine ⟨B, E, ?_, ?_, ?_, rateGapInput_rates B₀ numerical growth, fun a => ?_⟩
  · refine ⟨fun a => ?_, fun a t past => ?_, compact, inside, fun a => range _, ?_, fun a => ?_, fun a => ?_⟩
    · rw [test a]
      exact whole a
    · rw [cuts a] at past
      have old := Y.references (point a) t ((U.test a).geometry_backstep ▸ past)
      have source : packetRealSourcePath (B.test a) t = packetRealSourcePath (U.test a) t := by
        rw [test a]
        change Fin.append ((U.test a).ordinary.real_reference t) (fun l => (Complex.exp ((Q a).freeLog t l)).re) = _
        rw [(agrees a).free]
        rfl
      rw [source, test a]
      exact ⟨old.1, ((agrees a).background t past).trans old.2⟩
    · exact slow.reindex _
    · rw [test a]
      exact Y.ordinary (point a)
    · rw [cuts a]
      exact (point a).started.trans (Y.started (point a))
  · obtain ⟨p, large, rooms⟩ := Y.angular
    refine ⟨p, large, fun a => ?_⟩
    obtain ⟨eps, side, upper, buffer, first⟩ := rooms (point a)
    rw [test a]
    have past {sign : Bool} {j : Fin m} {u : ℝ} (late : ((U.test a).geometry.room sign j).start < u) :
        (U.test a).geometry.commonStart < u := ((U.test a).geometry.common_start sign j).ge.trans_lt late
    refine ⟨eps, side, fun sign j u late => ?_, buffer, fun sign j root u late => ?_⟩
    · have h := upper sign j u late
      change _ ∧ _ ≤ 2 / (_ * (Q a).rate j u * (1 + (Q a).referenceLog j u) ^ _)
      rw [(agrees a).rate j (past late), (agrees a).logs j u (past late)]
      exact h
    · have h := first sign j root u late
      change -(1 / (Q a).rate j u) ≤ _
      rw [(agrees a).rate j (past late)]
      exact h
  · obtain ⟨H⟩ := Y.taylor
    refine ⟨⟨H.constant, H.constant_positive, H.smallJets, ?_, ?_, ?_⟩⟩
    · intro a j r low u hu late
      rw [test a] at hu late ⊢
      exact H.real_jet_bound (point a) j r low u hu late
    · intro L a j r positive low u hu late close
      rw [test a] at hu late close ⊢
      exact H.positive_jet_small L (point a) j r positive low u hu late
        (by rw [← (agrees a).anchor]; exact close)
    · intro a sign j l u v hz late
      rw [test a] at hz late ⊢
      exact H.comparison (point a) sign j l u v hz late
  · refine ⟨by rw [test a]; rfl, by rw [test a]; rfl, ?_, ?_, lifts a⟩
    · rw [test a]
      exact Y.joins (point a)
    · rw [test a]
      exact Y.side_power (point a)

/-- The carried tests over explicit path objects.
Source: `02-flags.tex:288–364,581–697`; `03-separation.tex:78–112`; `04-calculus.tex:34–77,223–241,663–694,795–855`. -/
theorem _root_.Hilbert16.CleanRoom.RoomRays.exists_tracked {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁}
    {A₁ : ControlledPacketTests F b₁ R₁ ι} {far : RateThreshold m} {gap : ℝ} (Y : RoomRays V.chart V.mark V.power W A₁ O far gap)
    (compact : IsCompact box) (inside : box ⊆ near) (range : ∀ i, MapsTo (O.value i) (interpolationStrip O.width) box)
    (slow : O.SlowAfter O.start) (point : κ → RealPoint V.chart A₁ O far gap)
    (Q : κ → FreePath F)
    (agrees : ∀ a, AgreesAfter (Y.actual.test (point a)).path (Q a) (Y.actual.test (point a)).geometry.commonStart)
    (start : ∀ a, (Q a).start ≤ (Y.actual.test (point a)).geometry.commonStart) (whole : ∀ a, (Q a).domain = univ)
    (explicit : ∀ a, ExplicitPath (Q a) (Y.actual.test (point a)).geometry.commonStart) :
    ∃ (B : ControlledPacketTests F b W κ) (E : ∀ a, PacketFlagEvaluation C (B.test a)),
      Tracked V near B (O.reindex fun a => (point a).member) box ∧ B.InAngularRooms ∧
        Nonempty (OrdinaryTaylorControl B W.taylorOrder) ∧ CommonFar B B.threshold ∧
        ∀ a, (B.test a).path = Q a ∧
          (B.test a).geometry.commonStart = (Y.actual.test (point a)).geometry.commonStart ∧
          (B.test a).geometry.epsilon = W.maximumJoinEpsilon ∧ (B.test a).geometry.sidePower = V.power ∧
          (E a).lift = (Y.seed (point a)).lift := by
  obtain ⟨B, E, rays, angular, taylor, common, data⟩ := Y.exists_trackedRays compact inside range slow point Q agrees start
    whole
  refine ⟨B, E, { rays with explicit := fun a => ?_ }, angular, taylor, common, data⟩
  rw [← (B.test a).geometry_backstep, (data a).2.1, (data a).1]
  exact explicit a

namespace Tracked

/-- Every request with a longer backstep is served on the same path objects, at all columns beyond one common threshold.
The rooms start between two given columns.
Source: `02-flags.tex:288–364,581–697`; `03-separation.tex:78–112,191–205`; `04-calculus.tex:34–77,223–241,663–694,795–855`. -/
theorem serve (S : RoomService V near) (anchors : PacketRegimeWitness C₀) (T : Tracked V near A O box)
    (shorter : R.backstep < W.backstep) (within : box ⊆ W.ordinary.larger) (bound : ℕ) (jet : W.jetOrder ≤ bound)
    (taylor : W.taylorOrder ≤ bound) (below : ∀ j, W.maximumJoinEpsilon j ≤ S.ceiling bound j) :
    ∃ (gap : ℝ) (far : RateThreshold m), 0 ≤ gap ∧ CommonFar A far ∧ ∀ {κ : Type} (index : κ → ι) (lower time : κ → ℝ),
      (∀ a, (A.test (index a)).workingAnchor - R.backstep < lower a - gap) → (∀ a, lower a < time a) →
      (∀ a, far.Ready (A.test (index a)).path (lower a - gap)) → (∀ a, far.Ready (A.test (index a)).path (time a)) →
      ∃ (B : ControlledPacketTests F b W κ) (E : ∀ a, PacketFlagEvaluation C (B.test a)),
        Tracked V near B (O.reindex index) box ∧ B.InAngularRooms ∧ Nonempty (OrdinaryTaylorControl B W.taylorOrder) ∧
          CommonFar B B.threshold ∧ ∀ a, (B.test a).path = (A.test (index a)).path ∧
            lower a ≤ (B.test a).geometry.commonStart ∧ (B.test a).geometry.commonStart < time a ∧
            (B.test a).geometry.epsilon = W.maximumJoinEpsilon ∧ (B.test a).geometry.sidePower = V.power ∧
            (E a).lift = V.mark (B.test a).path.freeLog := by
  obtain ⟨gap, gap0, rays⟩ := roomRays_of_explicit S.neighbourhood (S.servesStartsWith bound W jet taylor below)
    (S.slow V.order) V.room anchors
  obtain ⟨far, common, ⟨Y⟩⟩ := rays A shorter T.explicit O box T.compact T.inside within T.range T.slow
  refine ⟨gap, far, gap0, common, fun {κ} index lower time early before readyEarly ready => ?_⟩
  have late (a : κ) : (A.test (index a)).workingAnchor - R.backstep ≤ lower a := by linarith [early a]
  let point (a : κ) : RealPoint V.chart A O far gap := RealPoint.ofEarly gap0 (index a) (time a) (lower a) (before a)
    (early a) ((T.started (index a)).trans (early a).le) (T.ray (index a) (early a).le) (readyEarly a) (ready a)
  let U := Y.actual.reindex point
  have starts (a : κ) : lower a ≤ (U.test a).geometry.commonStart := Y.started (point a)
  have oldCut (a : κ) : (A.test (index a)).workingAnchor - R.backstep ≤ (U.test a).geometry.commonStart :=
    (late a).trans (starts a)
  have startQ (a : κ) : (A.test (index a)).path.start ≤ (U.test a).geometry.commonStart :=
    (A.test (index a)).path_backstep.trans (oldCut a)
  have sources (a : κ) (t : ℝ) : packetRealSourcePath (U.test a) t = packetRealSourcePath (A.test (index a)) t := by
    rw [T.source]
    change Fin.append ((Y.actual.test (point a)).ordinary.real_reference t) _ = _
    unfold freePathInput
    rw [Y.ordinary (point a), O.test_reference]
    congr 1
    funext l
    change (Complex.exp ((Y.actual.test (point a)).path.freeLog t l)).re = _
    rw [Y.free_log (point a)]
  have agrees (a : κ) : AgreesAfter (U.test a).path (A.test (index a)).path (U.test a).geometry.commonStart :=
    AgreesAfter.of_backgrounds (Y.free_log (point a)).symm (Y.anchor (point a)).symm
      ((T.explicit (index a)).free_marks.symm.trans (Y.marks (point a)).symm)
      (fun l => (Y.free_reference (point a) l).symm)
      (fun u past => by
        have new := (Y.references (point a) u ((U.test a).geometry_backstep ▸ past)).2
        have old := (T.references (index a) u ((oldCut a).trans_lt past)).2
        rw [old]
        refine Eq.trans ?_ new.symm
        exact congrArg V.chart.realBackgroundFunction (sources a u).symm)
      (U.test a).geometry.path_start (startQ a)
  obtain ⟨B, E, tracked, angular, taylor, rates, data⟩ := Y.exists_tracked T.compact T.inside T.range T.slow point
    (fun a => (A.test (index a)).path) agrees startQ (fun a => T.whole (index a))
    fun a => (T.explicit (index a)).mono (oldCut a)
  refine ⟨B, E, tracked, angular, taylor, rates, fun a => ?_⟩
  obtain ⟨path, start, joins, power, lift⟩ := data a
  refine ⟨path, ?_, ?_, joins, power, ?_⟩
  · rw [start]
    exact starts a
  · rw [start]
    exact Y.before (point a)
  · rw [lift, Y.lifts (point a), path]

end Tracked

#print axioms RoomRays.exists_trackedRays
#print axioms RoomRays.exists_tracked
#print axioms Tracked.of_later
#print axioms Tracked.serve

end Hilbert16.CleanRoom.JointGrowth
