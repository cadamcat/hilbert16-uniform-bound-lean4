import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
import Hilbert16.CleanRoom.Calculus.SharedRoomTests
import Hilbert16.CleanRoom.Tools.JointLawLowerNativeAnchors
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideAnchorMargins
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideAnchorTail
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideGeometry
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideRooms
import Hilbert16.CleanRoom.Tools.JointLawRetainedRoomAnchors
import Hilbert16.RequestRooms.AngularRooms
/-! # Profiled native anchors at a common raised side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Set
open private geometry_value from Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {targets : PacketTargets C W} {targets' : PacketTargets C R} {names : List (RateExpression m)}

/-- The prepared native family with spare backward range supplies
profiled angular anchors at the output request. On the chosen tail
each anchor keeps the original path, inputs, flag lifts, and good
contours. One enlarged side weight serves every test in this tail.
Source: 02-flags.tex:581–630; 03-separation.tex:91–112,142–147,191–205,1335–1392;
04-calculus.tex:34–77,245–313,717–785. -/
theorem nativeAnchorsOnRaisedCommonSides (I : IndependentAnchorTests targets names)
    (fit : R.Refines W) (spare : R.backstep + 2 ≤ W.backstep)
    (point : targets'.point = targets.point) (band : targets'.firstBand = targets.firstBand)
    (lifts : targets'.lift = targets.lift)
    (profile : OrdinaryAnchorProfileData I) (uniform : UniformAnchorGeometry I)
    (forward : I.family.UniformForwardThresholds)
    {eps : ℝ} (epsPositive : 0 < eps) (epsSmall : ∀ j, eps ≤ uniform.epsilon j)
    {rate : ℝ} (rates : ∀ q j u, (I.family.test q).geometry.commonStart < u →
      (I.family.test q).path.referenceLog j u ≤ rate * (I.family.test q).path.rate j u)
    {d : ℕ} (M : Fin d → Fin n → ℝ)
    (ordinary : ∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) :
    ∃ (N : ℕ) (J : IndependentAnchorTests targets' names),
      J.subsequence = (fun q => I.subsequence (q + N)) ∧ J.family.InAngularRooms ∧
      (∀ q, (J.family.test q).geometry.sidePower = (I.family.test (q + N)).geometry.sidePower) ∧
      Nonempty (OrdinaryAnchorProfileData J) ∧ Nonempty (UniformAnchorGeometry J) ∧ J.family.UniformForwardThresholds ∧
      (∀ q j u, (J.family.test q).geometry.commonStart < u →
        (J.family.test q).path.referenceLog j u ≤ rate * (J.family.test q).path.rate j u) ∧
      (∀ q z, OrdinaryConstraint b M ((J.family.test q).ordinary.value z)) ∧
      ∀ q, (I.family.test (q + N)).SameInputs (J.family.test q) ∧
        (J.family.test q).workingAnchor = (I.family.test (q + N)).workingAnchor ∧
        (I.family.test (q + N)).geometry.commonStart ≤ (J.family.test q).geometry.commonStart ∧
        (J.evaluation q).lift = (I.evaluation (q + N)).lift ∧
        (J.family.test q).geometry.epsilon = (I.family.test (q + N)).geometry.epsilon ∧
        ∀ sign j u, (J.family.test q).geometry.commonStart < u →
          ((J.family.test q).geometry.room sign j).good u = ((I.family.test (q + N)).geometry.room sign j).good u := by
  let K := nativeAnchorsOnWeakerRequest I fit point band lifts
  obtain ⟨⟨profileK⟩, ⟨uniformK⟩, forwardK, ratesK, ordinaryK⟩ :=
    nativeAnchorsOnWeakerRequest_profile I fit point band lifts profile uniform forward rates M ordinary
  let w := uniform.sideWeight + 1
  have raised (q : ℕ) : (I.family.test q).geometry.sideWeight + 1 ≤ w := by
    dsimp [w]
    linarith only [uniform.side_weight_bound q]
  have wPositive : 0 < w := (I.family.test 0).geometry.sideWeight_positive.trans_le (by linarith [raised 0])
  have paidWeight : R.minimumSideWeight ≤ w := (K.family.test 0).side_weight_guard.trans (by
    change (I.family.test 0).geometry.sideWeight ≤ w
    linarith [raised 0])
  have angles q j : eps ≤ (I.family.test q).geometry.epsilon j :=
    (epsSmall j).trans_eq (uniform.epsilon_fixed q j).symm
  obtain ⟨power, powerLarge, N, tail⟩ :=
    raisedSides_on_anchor_tail_with_margins I.family forward (independentAnchors_workingAnchor_tendsto I)
      wPositive.le epsPositive angles raised spare
  let c := max (2 * I.family.commonBound) (max 256 (48 * Real.exp 1))
  have big (q : ℕ) : 2 * (I.family.test q).geometry.constant ≤ c :=
    (mul_le_mul_of_nonneg_left (I.family.geometry_bound q) (by norm_num)).trans (le_max_left _ _)
  have cutInside q : (I.family.test (q + N)).geometry.commonStart <
      (I.family.test (q + N)).workingAnchor - R.backstep := by
    rw [(I.family.test (q + N)).geometry_backstep]
    linarith
  have oldPower q : (I.family.test (q + N)).geometry.bufferPower ≤ power :=
    (I.family.buffer_bound (q + N)).trans ((le_max_left _ _).trans powerLarge)
  have chosen (q : ℕ) :=
    exists_inwardSideRooms (I.family.test (q + N)).geometry (cutInside q) (by linarith [raised (q + N)])
      (big (q + N)) ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
      (oldPower q) (tail (q + N) (by omega)).1 (tail (q + N) (by omega)).2
  let S (q : ℕ) := (chosen q).choose
  let A := K.family.reindex (fun q => q + N)
  let G (q : ℕ) : AngularGeometry (A.test q).path := (S q).geometry
  have working q : (A.test q).workingAnchor = (I.family.test (q + N)).workingAnchor := rfl
  have cut q : (G q).commonStart = (A.test q).geometry.commonStart := rfl
  have inside q sign j : ((G q).room sign j).domain ⊆ ((A.test q).geometry.room sign j).domain := by
    intro z hz
    exact (I.family.test (q + N)).mem_weaken_domain fit ((S q).domain_subset sign j hz) ((S q).start sign j ▸ hz.1)
  have errorBound q u (past : (G q).commonStart ≤ u) : (G q).error.value u ≤ A.geometry_error.value u :=
    A.geometry_error_bound q u ((A.test q).geometry_backstep ▸ (cut q ▸ past))
  obtain ⟨B, tests, threshold, _, _⟩ :=
    Hilbert16.CleanRoom.ControlledPacketTests.onSubgeometry_with_side_guard A G (fun q => (cut q).ge) inside
      (fun _ => rfl) (fun _ => paidWeight) (fun _ => rfl) (fun _ => rfl) A.geometry_error errorBound
      (fun _ => rfl) c (fun _ => le_max_right _ _) power (fun _ => le_rfl)
  have value (q : ℕ) {Z : Type} (f : ∀ {P : FreePath F}, AngularGeometry P → Z) :
      f (B.test q).geometry = f (G q) := geometry_value (tests q).1 (tests q).2.2.1 f
  have anchor q : (B.test q).workingAnchor = (A.test q).workingAnchor := by
    rw [(tests q).2.2.2, cut q, (A.test q).geometry_backstep]
    ring
  have read q : AnchorSubroomReadback (K.family.test (q + N)) (B.test q) := by
    refine ⟨(tests q).1, (tests q).2.1, anchor q, ?_, ?_, ?_, ?_⟩
    · intro sign j
      rw [value q (fun D => (D.room sign j).domain)]
      exact inside q sign j
    · intro sign j r z hz
      have domain : z ∈ ((G q).room sign j).domain := by
        have h := (B.test q).ownerRegion_subset_domain sign j r hz
        rwa [value q (fun D => (D.room sign j).domain)] at h
      have transfer := inside q sign j domain
      have past : (A.test q).geometry.commonStart < z.re := by
        change (I.family.test (q + N)).workingAnchor - R.backstep < z.re
        rw [← (S q).start sign j]
        exact domain.1
      cases r
      · change z ∈ ((B.test q).geometry.room sign j).belowSide at hz
        rw [value q (fun D => (D.room sign j).belowSide)] at hz
        exact ⟨transfer, hz.2.trans ((S q).side sign j z.re past)⟩
      · change z ∈ ((B.test q).geometry.room sign j).collar at hz
        rw [value q (fun D => (D.room sign j).collar)] at hz
        have h := hz.2
        change |signedHeight sign z - ((S q).room sign j).good z.re| < _ at h
        rw [(S q).good sign j z.re past] at h
        exact ⟨transfer, h.trans_le ((S q).collar sign j z.re past)⟩
      · change z ∈ ((B.test q).geometry.room sign j).fringe at hz
        rw [value q (fun D => (D.room sign j).fringe)] at hz
        have h := hz.2.1
        change ((S q).room sign j).good z.re - ((S q).room sign j).collarWidth z.re < _ at h
        rw [(S q).good sign j z.re past] at h
        exact ⟨transfer, (sub_le_sub_left ((S q).collar sign j z.re past) _).trans_lt h,
          hz.2.2.trans ((S q).side sign j z.re past)⟩
    · intro sign j l z
      rw [value q (fun D => (D.determination sign j).background z l)]
      rfl
    · intro sign j l z
      rw [value q (fun D => (D.determination sign j).logarithm l z)]
      rfl
  have sameThreshold : B.threshold = K.family.threshold := threshold
  let J := IndependentAnchorTests.onSameCutSubrooms K N B read sameThreshold
  have anglesJ q j : (J.family.test q).geometry.epsilon j = uniform.epsilon j := by
    change (B.test q).geometry.epsilon j = _
    rw [value q (fun D => D.epsilon j)]
    exact uniform.epsilon_fixed (q + N) j
  have params : B.InAngularRooms := by
    refine ⟨⟨w, uniform.epsilon⟩, paidWeight, fun q => ⟨anglesJ q, value q (fun D => D.sideWeight), ?_, ?_, ?_⟩⟩
    · intro sign j u past
      rw [value q (fun D => (D.room sign j).start)] at past
      have widths := (chosen q).choose_spec.1 sign j u (((S q).start sign j) ▸ past)
      rw [value q (fun D => (D.room sign j).upper u), value q (fun D => (D.room sign j).side u),
        value q (fun D => (D.room sign j).sideWidth u), value q (fun D => D.constant),
        value q (fun D => D.bufferPower), (tests q).1]
      refine ⟨widths.1.le, ?_⟩
      change ((S q).room sign j).sideWidth u ≤ 2 / (c * (A.test q).path.rate j u *
        (1 + (A.test q).path.referenceLog j u) ^ power)
      rw [widths.2]
      apply div_le_div_of_nonneg_right (by norm_num)
      have before : ((I.family.test (q + N)).geometry.room sign j).start < u :=
        ((I.family.test (q + N)).geometry.common_start sign j).trans_lt
          ((cutInside q).trans ((S q).start sign j ▸ past))
      have rpos := (I.family.test (q + N)).geometry.rates_positive sign j u before
      have lpos := (I.family.test (q + N)).geometry.reference_positive sign j j u before
      change 0 ≤ c * (I.family.test (q + N)).path.rate j u *
        (1 + (I.family.test (q + N)).path.referenceLog j u) ^ power
      positivity
    · rw [value q (fun D => D.sidePower), value q (fun D => D.bufferPower)]
      change (I.family.test (q + N)).geometry.sidePower + 2 ≤ (power : ℝ)
      have h : (6 : ℝ) ≤ (power : ℝ) := by exact_mod_cast (le_max_right _ _).trans powerLarge
      linarith [(I.family.test (q + N)).geometry.sidePower_upper]
    · intro sign j first u past
      rw [value q (fun D => (D.room sign j).start)] at past
      rw [value q (fun D => (D.room sign j).lower u), (tests q).1]
      exact (chosen q).choose_spec.2 sign j first u ((S q).start sign j ▸ past)
  have start q : (J.family.test q).geometry.commonStart = (A.test q).geometry.commonStart :=
    (value q (fun D => D.commonStart)).trans (cut q)
  have geom : UniformAnchorGeometry J := {
    start := uniformK.start
    path_bound := fun q => by
      change (B.test q).path.start ≤ max ((B.test q).workingAnchor - R.backstep) _
      rw [(tests q).1, anchor q]
      exact uniformK.path_bound (q + N)
    polylogPower := uniformK.polylogPower
    polylog_bound := fun q => by
      change (B.test q).geometry.polylogPower ≤ _
      rw [value q (fun D => D.polylogPower)]
      exact uniformK.polylog_bound (q + N)
    bufferPower := power
    buffer_bound := fun q => (value q (fun D => D.bufferPower)).le
    sideWeight := w
    side_weight_bound := fun q => (value q (fun D => D.sideWeight)).le
    epsilon := uniform.epsilon
    epsilon_positive := uniform.epsilon_positive
    epsilon_fixed := anglesJ }
  refine ⟨N, J, rfl, params, fun q => value q (fun D => D.sidePower), ⟨OrdinaryAnchorProfileData.onSameCutSubrooms K N B read sameThreshold profileK⟩,
    ⟨geom⟩, IndependentAnchorTests.onSameCutSubrooms_forward K N B read sameThreshold forwardK, ?_, ?_, ?_⟩
  · intro q j u past
    rw [start q] at past
    change (B.test q).path.referenceLog j u ≤ rate * (B.test q).path.rate j u
    rw [(tests q).1]
    exact ratesK (q + N) j u past
  · intro q z
    change OrdinaryConstraint b M ((B.test q).ordinary.value z)
    rw [(tests q).2.1]
    exact ordinaryK (q + N) z
  · intro q
    refine ⟨?_, anchor q, ?_, rfl, value q (fun D => D.epsilon), fun sign j u past => ?_⟩
    · change (I.family.test (q + N)).SameInputs (B.test q)
      unfold PacketTest.SameInputs
      rw [(tests q).2.1, (tests q).1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [start q, (A.test q).geometry_backstep, working q]
      exact (I.family.test (q + N)).commonStart_le_weakenCut fit
    · change ((B.test q).geometry.room sign j).good u = _
      rw [value q (fun D => (D.room sign j).good u)]
      rw [start q] at past
      exact (S q).good sign j u past

#print axioms nativeAnchorsOnRaisedCommonSides

end Hilbert16.CleanRoom.JointGrowth
