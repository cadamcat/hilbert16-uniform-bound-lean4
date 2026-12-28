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
import Hilbert16.CleanRoom.Calculus.ColumnJets
import Hilbert16.CleanRoom.Calculus.RootChartServed
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # A serving of a chart from tests at the single trial points

A test of a request at one trial point, with the free path of the reference member, the ordinary test of the trial,
the logarithms and rates of the member at the point, angular rooms at common parameters, controlled backgrounds and a
flag evaluation of the chart at the marks, is a member of a serving. Members at all selected trial points with common
constants form a serving of the chart on the selected trials, when the rate and gap comparisons of the reference family
are ready at the points.
Source: `02-flags.tex:305–336,659–697,729–774`; `04-calculus.tex:36–77,95–127,223–241,705–711,747–786,927–939`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A test of a request which serves a chart at one trial point.
Source: `02-flags.tex:581–697,729–774`; `04-calculus.tex:46–127,223–241,795–855`. -/
structure FrameMember (C : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (power : ℝ)
    (W : PacketRequest m n k b) {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} (X : FrameTrials C near order A)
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
theorem FrameServing.exists_ofMembers {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {power : ℝ} {W : PacketRequest m n k b} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} (X : FrameTrials C near order A)
    {κ : Type} (index : κ → ι) {weight constant bound : ℝ} {polylog : ℕ} {error : VanishingModulus}
    (requested : W.minimumSideWeight ≤ weight) (boundPos : 0 < bound)
    (S : ∀ a, FrameMember C mark power W X (index a) weight constant bound polylog error)
    (ready : ∀ a, (rateGapThreshold A).Ready (A.test (index a)).path (X.point (index a)).re)
    (growth : ℝ) (growth_pos : 0 < growth)
    (grows : ∀ a (r : RepresentativeAt (C.logarithm (X.sign (index a)) (X.band (index a)) (X.band (index a)))
        (mark (A.test (index a)).path.freeLog (X.sign (index a)) (X.band (index a))) (X.input (index a))),
      GrowthAt F ((C.logarithm (X.sign (index a)) (X.band (index a)) (X.band (index a))).value r.representative)
        (X.input (index a)) (X.band (index a)) growth
        ((A.test (index a)).path.referenceLog (X.band (index a)) (X.point (index a)).re)) :
    ∃ Sv : FrameServing C mark power W (X.reindex index), ∀ a, Sv.actual.test a = (S a).test := by
  have cut (a : κ) : X.start (index a) ≤ (S a).test.workingAnchor - W.backstep :=
    (S a).started.trans (S a).test.geometry_backstep.le
  have anchorAt : (fun a => (A.test (index a)).path.anchor) = fun a => (S a).test.path.anchor :=
    funext fun a => (S a).anchor.symm
  obtain ⟨B, same, threshold, taylor⟩ := exists_stripFamily (R := W) (X.tests.reindex index)
    (fun a => (S a).test) (fun a => (S a).ordinary)
    (by
      exact ((X.slow.reindex index).later cut).slowAbout _)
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
theorem FrameServing.ofMembers {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {power : ℝ} {W : PacketRequest m n k b} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} (X : FrameTrials C near order A)
    {κ : Type} (index : κ → ι) {weight constant bound : ℝ} {polylog : ℕ} {error : VanishingModulus}
    (requested : W.minimumSideWeight ≤ weight) (boundPos : 0 < bound)
    (S : ∀ a, FrameMember C mark power W X (index a) weight constant bound polylog error)
    (ready : ∀ a, (rateGapThreshold A).Ready (A.test (index a)).path (X.point (index a)).re)
    (growth : ℝ) (growth_pos : 0 < growth)
    (grows : ∀ a (r : RepresentativeAt (C.logarithm (X.sign (index a)) (X.band (index a)) (X.band (index a)))
        (mark (A.test (index a)).path.freeLog (X.sign (index a)) (X.band (index a))) (X.input (index a))),
      GrowthAt F ((C.logarithm (X.sign (index a)) (X.band (index a)) (X.band (index a))).value r.representative)
        (X.input (index a)) (X.band (index a)) growth
        ((A.test (index a)).path.referenceLog (X.band (index a)) (X.point (index a)).re)) :
    Nonempty (FrameServing C mark power W (X.reindex index)) :=
  let ⟨Sv, _⟩ := FrameServing.exists_ofMembers X index requested boundPos S ready growth growth_pos grows
  ⟨Sv⟩

end Hilbert16.CleanRoom
