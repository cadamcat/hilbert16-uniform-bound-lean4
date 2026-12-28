import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.CurvePath
import Hilbert16.CleanRoom.Calculus.FrameMembers
import Hilbert16.CleanRoom.Calculus.MemberRestart
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.ReferenceValuesAt
import Hilbert16.CleanRoom.Calculus.RootChartServed
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialReadiness
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomTrials
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.RequestRooms.AngularRooms
/-! # Members of a family of anchor-window trials -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A test of a request which serves a chart at one trial point.
Source: `02-flags.tex:581–697,729–774`; `04-calculus.tex:46–127,223–241,795–855`. -/
structure WindowFrameMember (C : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (power : ℝ)
    (W : PacketRequest m n k b) {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} (X : WindowFrameTrials C near order A)
    (i : ι) (weight constant bound : ℝ) (polylog : ℕ) (error : VanishingModulus) where
  test : PacketTest F n b W
  evaluation : PacketFlagEvaluation C test
  background : Bool → Fin m → Fin m → ControlledBackground W.taylorOrder
  ordinary : test.ordinary = X.tests.test W.jetOrder i
  free_log : test.path.freeLog = (A.test i).path.freeLog
  anchor : test.path.anchor = (A.test i).path.anchor
  rules : FollowsFreeRules test.path
  marks : test.path.uncappedAnchor = freeMarks (A.test i).path
  real : ∀ l, test.path.referenceLog (F.freeNode l) = (A.test i).path.referenceLog (F.freeNode l)
  started : X.start i ≤ test.geometry.commonStart
  before : test.geometry.commonStart < (X.point i).re
  values : ∀ l, test.path.referenceLog l (X.point i).re = (A.test i).path.referenceLog l (X.point i).re ∧
    test.path.rate l (X.point i).re = (A.test i).path.rate l (X.point i).re
  usable : X.point i ∈ usablePacketBand test (X.sign i) (X.band i)
  clear : ∀ p, ((A.test i).geometry.room (X.sign i) p).good (X.point i).re -
      ((A.test i).geometry.room (X.sign i) p).collarWidth (X.point i).re < signedHeight (X.sign i) (X.point i) →
    (test.geometry.room (X.sign i) p).good (X.point i).re +
      (test.geometry.room (X.sign i) p).collarWidth (X.point i).re < signedHeight (X.sign i) (X.point i)
  constant_le : test.geometry.constant ≤ constant
  power_le : test.geometry.polylogPower ≤ polylog
  buffer_le : test.geometry.bufferPower ≤ 8
  error_le : ∀ u, test.workingAnchor - W.backstep ≤ u → test.geometry.error.value u ≤ error.value u
  side_power : test.geometry.sidePower = power
  epsilon_eq : test.geometry.epsilon = W.maximumJoinEpsilon
  angular : test.InAngularRoomsAt ⟨weight, W.maximumJoinEpsilon⟩
  thin : ∀ sign j z, z ∈ (test.geometry.room sign j).domain → |z.im| < X.tests.width / 2
  controls : ∀ sign j l, (background sign j l).constant ≤ bound ∧
    (∀ u, (background sign j l).reference u = (test.path.referenceBackground u l : ℂ)) ∧
    ∀ z ∈ (test.geometry.room sign j).domain, z ∈ (background sign j l).domain ∧
      (background sign j l).value z = (test.geometry.determination sign j).background z l
  references : ∀ t : ℝ, test.workingAnchor - W.backstep < t →
    packetRealSourcePath test t ∈ C.realDomain ∧
      test.path.referenceBackground t = C.realBackgroundFunction (packetRealSourcePath test t)
  lift : evaluation.lift = mark (A.test i).path.freeLog
  real_lift : ∀ sign (t : ℝ), test.workingAnchor - W.backstep < t →
    evaluation.lift sign C.firstBand = C.realLift (packetRealSourcePath test t)

/-- Members at the selected trial points with common constants serve the chart on the selected trials, when the rate
and gap comparisons of the reference family are ready at the points.
Source: `04-calculus.tex:36–77,95–127,223–241,705–711,747–786,927–939`. -/
theorem WindowFrameServing.exists_ofMembers {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {power : ℝ} {W : PacketRequest m n k b} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} (X : WindowFrameTrials C near order A)
    {κ : Type} (index : κ → ι) {weight constant bound : ℝ} {polylog : ℕ} {error : VanishingModulus}
    (requested : W.minimumSideWeight ≤ weight) (boundPos : 0 < bound)
    (S : ∀ a, WindowFrameMember C mark power W X (index a) weight constant bound polylog error)
    (ready : ∀ a, (rateGapThreshold A).Ready (A.test (index a)).path (X.point (index a)).re)
    (growth : ℝ) (growth_pos : 0 < growth)
    (grows : ∀ a (r : RepresentativeAt (C.logarithm (X.sign (index a)) (X.band (index a)) (X.band (index a)))
        (mark (A.test (index a)).path.freeLog (X.sign (index a)) (X.band (index a))) (X.input (index a))),
      GrowthAt F ((C.logarithm (X.sign (index a)) (X.band (index a)) (X.band (index a))).value r.representative)
        (X.input (index a)) (X.band (index a)) growth
        ((A.test (index a)).path.referenceLog (X.band (index a)) (X.point (index a)).re)) :
    ∃ Sv : WindowFrameServing C mark power W (X.reindex index), ∀ a, Sv.actual.test a = (S a).test := by
  have cut (a : κ) : X.start (index a) ≤ (S a).test.workingAnchor - W.backstep :=
    (S a).started.trans (S a).test.geometry_backstep.le
  have anchorAt : (fun a => (A.test (index a)).path.anchor) = fun a => (S a).test.path.anchor :=
    funext fun a => (S a).anchor.symm
  obtain ⟨B, same, threshold, taylor⟩ := exists_stripFamily (R := W) (X.tests.reindex index)
    (fun a => (S a).test) (fun a => (S a).ordinary)
    (by
      rw [← anchorAt]
      exact (X.slow.reindex index).later cut)
    (fun a => (S a).thin) (rateGapThreshold A) (fun _ h => (rateGapThreshold_shape A h).1)
    (fun _ h => rateGapThreshold_complete A h)
    (fun a => by rw [(S a).anchor]; exact A.anchor_floor (index a)) (fun a => (S a).rules)
    (capControl_of_free A.cap_control _ index (fun a => (S a).real)
      fun a => (X.start_after _).trans (cut a))
    boundPos error
    (fun a => ⟨(S a).constant_le, (S a).power_le, (S a).buffer_le, (S a).error_le⟩)
    (fun a => (S a).background) (fun a sign j l => (S a).controls sign j l)
  have testAt (a : κ) : B.test a = (S a).test := congrFun same a
  have seeds (a : κ) : ∃ e : PacketFlagEvaluation C (B.test a), e.lift = mark (A.test (index a)).path.freeLog ∧
      ∀ sign (t : ℝ), (B.test a).workingAnchor - W.backstep < t →
        e.lift sign C.firstBand = C.realLift (packetRealSourcePath (B.test a) t) := by
    rw [testAt]
    exact ⟨(S a).evaluation, (S a).lift, (S a).real_lift⟩
  choose seed lift realLift using seeds
  refine ⟨{
    actual := B
    free_log := fun a => by rw [testAt]; exact (S a).free_log
    anchor := fun a => by rw [testAt]; exact (S a).anchor
    marks := fun a => by rw [testAt]; exact (S a).marks
    free_reference := fun a => by rw [testAt]; exact (S a).real
    joins := fun a => by rw [testAt]; exact (S a).epsilon_eq
    side_power := fun a => by rw [testAt]; exact (S a).side_power
    buffers := fun a => by rw [testAt]; exact (S a).buffer_le
    ordinary := fun a => by rw [testAt]; exact (S a).ordinary
    started := fun a => by rw [testAt]; exact (S a).started
    before := fun a => by rw [testAt]; exact (S a).before
    references := fun a t past => by rw [testAt] at past ⊢; exact (S a).references t past
    logarithm_eq := fun a l => by rw [testAt]; exact ((S a).values l).1
    rate_eq := fun a l => by rw [testAt]; exact ((S a).values l).2
    usable := fun a => by rw [testAt]; exact (S a).usable
    clear := fun a p over => by rw [testAt]; exact (S a).clear p over
    threshold_rateGap := fun e used => (rateGapThreshold_shape A (threshold ▸ used)).1
    ready := ?_
    angular := ⟨⟨weight, W.maximumJoinEpsilon⟩, requested, fun a => by rw [testAt]; exact (S a).angular⟩
    taylor := taylor
    seed := seed
    lifts := lift
    real_lift := realLift
    growth := growth
    growth_pos := growth_pos
    grows := grows }, testAt⟩
  · intro a e mem shape
    rw [testAt]
    change e.2 ≤ e.1.eval (S a).test.path (X.point (index a)).re
    rw [shape.eval_congr (S a).values]
    rw [threshold] at mem
    exact ready a e mem

/-- Members at the selected trial points with common constants serve the chart on the selected trials, when the rate
and gap comparisons of the reference family are ready at the points.
Source: `04-calculus.tex:36–77,95–127,223–241,705–711,747–786,927–939`. -/
theorem WindowFrameServing.ofMembers {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {power : ℝ} {W : PacketRequest m n k b} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} (X : WindowFrameTrials C near order A)
    {κ : Type} (index : κ → ι) {weight constant bound : ℝ} {polylog : ℕ} {error : VanishingModulus}
    (requested : W.minimumSideWeight ≤ weight) (boundPos : 0 < bound)
    (S : ∀ a, WindowFrameMember C mark power W X (index a) weight constant bound polylog error)
    (ready : ∀ a, (rateGapThreshold A).Ready (A.test (index a)).path (X.point (index a)).re)
    (growth : ℝ) (growth_pos : 0 < growth)
    (grows : ∀ a (r : RepresentativeAt (C.logarithm (X.sign (index a)) (X.band (index a)) (X.band (index a)))
        (mark (A.test (index a)).path.freeLog (X.sign (index a)) (X.band (index a))) (X.input (index a))),
      GrowthAt F ((C.logarithm (X.sign (index a)) (X.band (index a)) (X.band (index a))).value r.representative)
        (X.input (index a)) (X.band (index a)) growth
        ((A.test (index a)).path.referenceLog (X.band (index a)) (X.point (index a)).re)) :
    Nonempty (WindowFrameServing C mark power W (X.reindex index)) :=
  let ⟨Sv, _⟩ := WindowFrameServing.exists_ofMembers X index requested boundPos S ready growth growth_pos grows
  ⟨Sv⟩

/-- A member on the trials with earlier starts whose rooms begin after the original start is a member on the original
trials. Source: `04-calculus.tex:46–77,795–855`. -/
def WindowFrameMember.ofEarlier {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
    {W : PacketRequest m n k b} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} {Y : WindowFrameTrials C near order A}
    {start : ι → ℝ} {early : ∀ i, start i ≤ Y.start i} {after : ∀ i, (A.test i).workingAnchor - R₁.backstep ≤ start i}
    {slow : Y.tests.SlowAbout (fun i => (A.test i).path.anchor) start}
    {real : ∀ i (t : ℝ), start i < t → freePathInput (A.test i).path (Y.tests.reference i) t ∈ C.realDomain}
    {i : ι} {weight constant bound : ℝ} {polylog : ℕ} {error : VanishingModulus}
    (M : WindowFrameMember C mark power W (Y.earlier start early after slow real) i weight constant bound polylog error)
    (late : Y.start i ≤ M.test.geometry.commonStart) :
    WindowFrameMember C mark power W Y i weight constant bound polylog error :=
  have forward : ∀ z : ℂ, (Y.tests.test W.jetOrder i).start < z.re → |z.im| < M.test.ordinary.halfWidth →
      z ∈ M.test.ordinary.domain := by
    rw [M.ordinary]
    exact (Y.tests.test W.jetOrder i).forward_domain
  have early' : (Y.tests.test W.jetOrder i).start ≤ M.test.workingAnchor - W.backstep := by
    rw [Y.tests.test_start, ← M.test.geometry_backstep]
    exact (Y.tests_started i).trans late
  { test := M.test.withDeclaredStart _ forward early'
    evaluation := M.evaluation.withDeclaredStart _ forward early'
    background := M.background
    ordinary := by
      obtain ⟨forward', same⟩ := StripTests.withStart_test Y.tests start W.jetOrder i
      exact OrdinaryTest.withDeclaredStart_eq_of (M.ordinary.trans same) forward
    free_log := M.free_log
    anchor := M.anchor
    rules := M.rules
    marks := M.marks
    real := M.real
    started := late
    before := M.before
    values := M.values
    usable := M.usable
    clear := M.clear
    constant_le := M.constant_le
    power_le := M.power_le
    buffer_le := M.buffer_le
    error_le := M.error_le
    side_power := M.side_power
    epsilon_eq := M.epsilon_eq
    angular := M.angular
    thin := M.thin
    controls := M.controls
    references := M.references
    lift := M.lift
    real_lift := M.real_lift }

theorem WindowFrameMember.ofEarlier_test {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {power : ℝ} {W : PacketRequest m n k b} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} {Y : WindowFrameTrials C near order A}
    {start : ι → ℝ} {early : ∀ i, start i ≤ Y.start i} {after : ∀ i, (A.test i).workingAnchor - R₁.backstep ≤ start i}
    {slow : Y.tests.SlowAbout (fun i => (A.test i).path.anchor) start}
    {real : ∀ i (t : ℝ), start i < t → freePathInput (A.test i).path (Y.tests.reference i) t ∈ C.realDomain}
    {i : ι} {weight constant bound : ℝ} {polylog : ℕ} {error : VanishingModulus}
    (M : WindowFrameMember C mark power W (Y.earlier start early after slow real) i weight constant bound polylog error)
    (late : Y.start i ≤ M.test.geometry.commonStart) :
    (M.ofEarlier late).test.geometry.commonStart = M.test.geometry.commonStart ∧
      (M.ofEarlier late).test.path = M.test.path :=
  ⟨rfl, rfl⟩

/-- A member on reindexed trials is a member on the trials at its index. -/
def WindowFrameMember.ofReindex {Tag' : Type} {C : PacketCore Tag' F n b} {mark' : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag'}
    {power : ℝ} {W' : PacketRequest m n k b} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι κ : Type} {A : ControlledPacketTests F b₁ R₁ ι} {Y : WindowFrameTrials C near order A}
    {index : κ → ι} {x : κ} {weight' constant bound : ℝ} {polylog : ℕ} {error : VanishingModulus}
    (M : WindowFrameMember C mark' power W' (Y.reindex index) x weight' constant bound polylog error) :
    WindowFrameMember C mark' power W' Y (index x) weight' constant bound polylog error :=
  { M with }

/-- A curve path over a trial, with the real background of the chart along the trial near the point, has the
logarithms and rates of the reference member at the point. Source: `02-flags.tex:288–336`; `04-calculus.tex:663–694`. -/
theorem WindowFrameTrials.curve_values {C : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order n₁ : ℕ}
    {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι}
    (Y : WindowFrameTrials C near order A) (first : 1 ≤ order) (i : ι) {g : ℝ → Space m} {smooth : ContDiff ℝ ∞ g}
    {lower : ℝ} (before : lower < (Y.point i).re)
    (agree : ∀ t, lower ≤ t → g t = C.realBackgroundFunction (freePathInput (A.test i).path (Y.tests.reference i) t)) :
    ∀ l, (curvePath (A.test i).path (A.free_rules i) g smooth).referenceLog l (Y.point i).re =
        (A.test i).path.referenceLog l (Y.point i).re ∧
      (curvePath (A.test i).path (A.free_rules i) g smooth).rate l (Y.point i).re =
        (A.test i).path.rate l (Y.point i).re := by
  have germ : g =ᶠ[𝓝 (Y.point i).re]
      fun t => C.realBackgroundFunction (freePathInput (A.test i).path (Y.tests.reference i) t) := by
    filter_upwards [eventually_gt_nhds before] with t ht
    exact agree t ht.le
  have started : (A.test i).path.start < (Y.point i).re :=
    ((A.test i).path_backstep.trans (Y.start_after i)).trans_lt (Y.start_before i)
  have jet (l : Fin m) (r : ℕ) (small : r ≤ order) :
      realJet r (fun t => (g t l : ℂ)) (Y.point i).re =
        realJet r (fun t => ((A.test i).path.referenceBackground t l : ℂ)) (Y.point i).re := by
    rw [← Y.background_jets i l r small]
    have germL : (fun t => (g t l : ℂ)) =ᶠ[𝓝 (Y.point i).re]
        fun t => (C.realBackgroundFunction (freePathInput (A.test i).path (Y.tests.reference i) t) l : ℂ) := by
      filter_upwards [germ] with t ht
      rw [ht]
    simp only [realJet, ← iteratedDeriv_eq_iterate]
    exact germL.iteratedDeriv_eq r
  exact FreePath.log_rate_eq_at (P := (A.test i).path) (Q := curvePath (A.test i).path (A.free_rules i) g smooth) rfl
    started started
    (fun l => by
      show g (Y.point i).re l = _
      have h := jet l 0 (Nat.zero_le _)
      simpa only [realJet, Function.iterate_zero, id_eq, Complex.ofReal_inj] using h)
    (fun l => by
      show deriv (fun t => g t l) (Y.point i).re = _
      have h := jet l 1 first
      rw [congrFun (Hilbert16.ImplicitRoots.realJet_ofReal 1 _) (Y.point i).re,
        congrFun (Hilbert16.ImplicitRoots.realJet_ofReal 1 _) (Y.point i).re] at h
      simpa only [Complex.ofReal_inj, iteratedDeriv_one] using h)

#print axioms WindowFrameServing.exists_ofMembers
#print axioms WindowFrameTrials.curve_values

end Hilbert16.CleanRoom
