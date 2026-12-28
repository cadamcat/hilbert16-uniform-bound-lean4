import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedInside
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawActualOrdinaryTaylor
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawLaterBands
import Hilbert16.CleanRoom.Tools.JointLawLoweredSideRooms
import Hilbert16.CleanRoom.Tools.JointLawNativeTaylorOrder
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawReplyHorizontalPhase
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWidePhase
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The later request on tracked tests

Tracked tests continue at every later request on the same path objects. The later rooms lie inside the earlier ones, the
retained joins keep their angles and good contours, and one answered request bounds the horizontal phases on the whole
rooms. The side power decreases strictly and stays above two.
Source: `02-flags.tex:352–364,389–407,581–634,659–697`; `03-separation.tex:43–54,91–112,142–147,191–205,1335–1392`;
`04-calculus.tex:34–77,95–158,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open private concatenatePath from Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {R W : PacketRequest m n k b}

/-- An ordinary test is determined by its functions and its strip. -/
theorem ordinaryTest_eq {N : ℕ} {T U : OrdinaryTest n b N} (domain : T.domain = U.domain) (value : T.value = U.value)
    (start : T.start = U.start) (width : T.halfWidth = U.halfWidth) (reference : T.real_reference = U.real_reference) :
    T = U := by
  cases T
  cases U
  cases domain
  cases value
  cases start
  cases width
  cases reference
  rfl

/-- The tests of a strip at a smaller order. -/
theorem _root_.Hilbert16.CleanRoom.StripTests.test_weaken {ι : Type} (O : StripTests n b ι) {N M : ℕ} (h : M ≤ N) (i : ι) :
    (O.test N i).weaken h = O.test M i :=
  ordinaryTest_eq ((O.test_domain N i).trans (O.test_domain M i).symm) ((O.test_value N i).trans (O.test_value M i).symm)
    ((O.test_start N i).trans (O.test_start M i).symm) ((O.test_width N i).trans (O.test_width M i).symm)
    ((O.test_reference N i).trans (O.test_reference M i).symm)

/-- Later tests of one request on the paths of tracked tests: their rooms lie inside the earlier ones, the retained joins
keep their contours and have thinner collars, and the horizontal phases have one bound on the whole rooms.
Source: `02-flags.tex:352–364,581–634`; `03-separation.tex:91–112,142–147,191–205,1335–1392`; `04-calculus.tex:34–77`. -/
structure LaterTracked (V : ServedChart C) (near : Set (ComplexSpace n)) (O : StripTests n b ℕ)
    (box : Set (ComplexSpace n)) (joins : Finset (Fin m)) (A : ControlledPacketTests F b R ℕ)
    (E : ∀ i, PacketFlagEvaluation C (A.test i)) (delay power : ℝ) (B : ControlledPacketTests F b W ℕ)
    (seed : ∀ i, PacketFlagEvaluation C (B.test i)) : Prop where
  tests : LaterTests joins A E B seed delay
  tracked : Tracked V near B O box
  angular : B.InAngularRooms
  taylor : Nonempty (OrdinaryTaylorControl B W.taylorOrder)
  rates : CommonFar B B.threshold
  phase : UniformHorizontalPhase B
  path : ∀ i, (B.test i).path = (A.test i).path
  anchor : ∀ i, (A.test i).workingAnchor ≤ (B.test i).workingAnchor
  side_power : ∀ i, (B.test i).geometry.sidePower = power
  rooms : ∀ i sign j, ((B.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain
  collars : ∀ i sign j, j ∈ joins → ((B.test i).geometry.room sign j).collar ⊆ ((A.test i).geometry.room sign j).collar

variable {V : ServedChart C} {near : Set (ComplexSpace n)} {A : ControlledPacketTests F b R ℕ} {O : StripTests n b ℕ}
  {box : Set (ComplexSpace n)}

set_option maxHeartbeats 4000000 in
/-- Continue the tracked family using a phase reader with a specified
admission and literal reading cut. -/
theorem Tracked.later_with_phase (S : RoomService V near) (anchors : PacketRegimeWitness C₀) (T : Tracked V near A O box)
    (forward : A.UniformClockFreeThresholds) (angular : A.InAngularRooms) (E : ∀ i, PacketFlagEvaluation C (A.test i))
    (lifts : ∀ i, (E i).lift = V.mark (A.test i).path.freeLog) {p : ℝ} (large : 2 < p) (high : p ≤ V.power)
    (powers : ∀ i, p ≤ (A.test i).geometry.sidePower) {joins : Finset (Fin m)} (shorter : R.backstep < W.backstep)
    (held : ∀ i j, j ∈ joins → (A.test i).geometry.epsilon j ≤ W.maximumJoinEpsilon j)
    (bound : ℕ) (jet : W.jetOrder ≤ bound) (taylor : W.taylorOrder ≤ bound)
    (below : ∀ j, W.maximumJoinEpsilon j ≤ S.ceiling bound j) {admission reading : PacketRequest m n k b}
    (phaseReader : ReserveDraft.HorizontalPhaseReader (ι := ℕ) V.carrier admission reading)
    (fit : ControlFit admission W) (room : W.ordinary.larger ⊆ admission.ordinary.larger) {enter : ℝ}
    (values : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      (A.test i).geometry.commonStart + enter ≤ z.re → O.value i z ∈ W.ordinary.larger) (wait : ℝ) :
    ∃ (power delay : ℝ) (B : ControlledPacketTests F b W ℕ) (seed : ∀ i, PacketFlagEvaluation C (B.test i)),
      2 < power ∧ power < p ∧ LaterTracked V near O box joins A E delay power B seed ∧
        ∀ i, (A.test i).geometry.commonStart + wait ≤ (B.test i).geometry.commonStart := by
  obtain ⟨⟨side, eps⟩, _, rooms⟩ := angular
  have angles (i : ℕ) (j : Fin m) : (A.test i).geometry.epsilon j = eps j := (rooms i).1 j
  have epsPositive (j : Fin m) : 0 < eps j := angles 0 j ▸ (A.test 0).geometry.epsilon_positive j
  obtain ⟨O₁, contains⟩ := exists_ordinaryRoom_containing b T.compact
  let cap (j : Fin m) : ℝ := if j ∈ joins then eps j else min (W.maximumJoinEpsilon j) (eps j / 2)
  have capPositive (j : Fin m) : 0 < cap j := by
    dsimp only [cap]
    split
    · exact epsPositive j
    · exact lt_min (W.maximumJoinEpsilon_positive j) (half_pos (epsPositive j))
  let Q : PacketRequest m n k b := { W with
    minimumSideWeight := max W.minimumSideWeight (side + 1)
    minimumSideWeight_positive := lt_max_of_lt_left W.minimumSideWeight_positive
    maximumJoinEpsilon := cap
    maximumJoinEpsilon_positive := capPositive
    jetOrder := max W.jetOrder W.taylorOrder
    ordinary := O₁ }
  have fitQ : ControlFit W Q := by
    refine ⟨le_max_left _ _, fun j => ?_, le_max_left _ _, le_rfl, le_rfl⟩
    change cap j ≤ _
    dsimp only [cap]
    split
    · next here => exact angles 0 j ▸ held 0 j here
    · exact min_le_left _ _
  let K := (2 + p) / 2
  have K2 : 2 < K := by dsimp only [K]; linarith
  have Kp : K < p := by dsimp only [K]; linarith
  -- the served rooms inside the earlier ones
  obtain ⟨B₃, E₃, delay₃, L₃, T₃, angular₃, rates₃, inside₃, facts₃⟩ := T.exists_inside (W := Q) S anchors forward E lifts
    angles K2.le (Kp.le.trans high) (fun i => Kp.le.trans (powers i)) (joins := joins) shorter contains
    (fun i => (add_le_add_left (rooms i).2.1.le 1).trans (le_max_right _ _))
    (fun j here => if_pos here)
    (fun j here => by
      change 2 * cap j ≤ eps j
      rw [show cap j = min (W.maximumJoinEpsilon j) (eps j / 2) from if_neg here]
      linarith [min_le_right (W.maximumJoinEpsilon j) (eps j / 2)])
    bound (max_le jet taylor) taylor (fun j => (fitQ.angle j).trans (below j)) (max 0 (max enter wait))
  have start₃ (i : ℕ) : (A.test i).geometry.commonStart + max 0 (max enter wait) ≤ (B₃.test i).geometry.commonStart :=
    (facts₃ i).2.1
  have ordinary₃ (i : ℕ) : (B₃.test i).ordinary.value = O.value i := by rw [T₃.ordinary i, O.test_value]
  have range₃ : PacketFamilyOrdinaryRange B₃ W.ordinary := by
    intro i sign j z here
    rw [ordinary₃ i]
    refine values i sign j z (inside₃ i sign j here) ?_
    have past : (B₃.test i).geometry.commonStart < z.re := ((B₃.test i).geometry.common_start sign j).symm.trans_lt here.1
    linarith [start₃ i, le_max_left enter wait, le_max_right 0 (max enter wait)]
  have forward₃ := uniformForward_onPath forward rates₃ (fun i => (facts₃ i).1) L₃.starts
  -- one answered request bounds the phases below the sides
  have carried₃ : V.carrier.Carries B₃ := V.carrier_carries.mpr
    ⟨T₃.rulesTo, fun i => (facts₃ i).2.2.1.trans_le (Kp.le.trans high), T₃.references,
      ordinaryTaylorAt_of_derivativeTaylor B₃ (le_max_right W.jetOrder W.taylorOrder) le_rfl⟩
  obtain ⟨phaseBound, U, far, commonFar, phase⟩ := phaseReader B₃ angular₃ carried₃ E₃ (fit.trans fitQ)
    (fit.taylor.trans (le_max_right _ _)) (fun i sign j z here => room (range₃ i sign j z here))
  obtain ⟨ready₃, readyPositive, ready⟩ := commonFar_after_delay forward₃ commonFar
  -- the sides move below the earlier sides
  let power := (2 + K) / 2
  have power2 : 2 < power := by dsimp only [power]; linarith
  have powerK : power < K := by dsimp only [power]; linarith
  obtain ⟨⟨side₃, eps₃⟩, _, rooms₃⟩ := id angular₃
  let c := max (2 * A.commonBound) (max (2 * B₃.commonBound) (max 512 (96 * Real.exp 1)))
  obtain ⟨_, delay₄, B₄, E₄, _, one, angular₄, parameters, read₄, widths, facts₄, below, _⟩ :=
    loweredSideRooms_after_common_delay B₃ forward₃ E₃ capPositive
      (fun i j => congrFun (facts₃ i).2.2.2 j) (w := side₃) (c := c) (K := power) (κ := K - power)
      (fun i => (rooms₃ i).2.1.le) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) power2.le (sub_nonneg.mpr powerK.le)
      (fun i => by rw [add_sub_cancel, (facts₃ i).2.2.1]) 0
  have below₄ := below (sub_pos.mpr powerK)
  have start₄ (i : ℕ) : (B₃.test i).geometry.commonStart ≤ (B₄.test i).geometry.commonStart := by
    rw [(facts₄ i).2.2.2.1]
    linarith
  have path₄ (i : ℕ) : (B₄.test i).path = (A.test i).path := (facts₄ i).1.trans (facts₃ i).1
  have L₄ : LaterTests joins A E B₄ E₄ (delay₃ + delay₄) := by
    refine ⟨fun i => concatenatePath (L₃.path i) ?_, fun i => (L₃.starts i).trans (start₄ i), fun i => ?_, fun i => ?_,
      fun i j here => ?_, fun i sign j here u late => ?_⟩
    · unfold SamePacketPath
      rw [(facts₄ i).1, (facts₄ i).2.1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [(facts₄ i).2.2.1]
      linarith [L₃.anchors i]
    · exact (facts₄ i).2.2.2.2.1.trans (L₃.lifts i)
    · exact (congrFun (facts₄ i).2.2.2.2.2.1 j).trans (L₃.angles i j here)
    · exact ((facts₄ i).2.2.2.2.2.2 sign j u late).trans (L₃.contours i sign j here u ((start₄ i).trans_lt late))
  -- one more delay after which the phase bound holds
  let d := max ready₃ (max W.backstep (U + B₃.anchorFloor + W.backstep))
  have dPositive : 0 ≤ d := readyPositive.trans (le_max_left _ _)
  obtain ⟨B₅, E₅, L₅, angular₅, read₅, facts₅⟩ := L₄.cut angular₄ d dPositive
  have start₅ (i : ℕ) : (B₃.test i).geometry.commonStart + d ≤ (B₅.test i).geometry.commonStart := by
    rw [(facts₅ i).2.2.start]
    linarith [start₄ i]
  have inside₅ (i : ℕ) (sign : Bool) (j : Fin m) :
      ((B₅.test i).geometry.room sign j).domain ⊆ ((B₃.test i).geometry.room sign j).belowSide :=
    (read₅.domains i sign j).trans (below₄ i sign j)
  have path₅ (i : ℕ) : (B₅.test i).path = (A.test i).path := (facts₅ i).2.2.path.trans (path₄ i)
  have read₃₅ := read₄.trans read₅
  have phase₅ : UniformHorizontalPhase B₅ := by
    refine ⟨phaseBound, U, fun i sign j z here late => ?_⟩
    have past : (B₅.test i).geometry.commonStart < z.re := ((B₅.test i).geometry.common_start sign j).symm.trans_lt here.1
    have after := (start₅ i).trans_lt past
    have localLog : (fun w => (((B₅.test i).geometry.determination sign j).logarithm j w).im)
        =ᶠ[𝓝 z] (fun w => (((B₃.test i).geometry.determination sign j).logarithm j w).im) := by
      filter_upwards [((B₅.test i).geometry.room sign j).isOpen_domain.mem_nhds here] with w hw
      exact congrArg Complex.im (read₃₅.logarithm i sign j w hw)
    rw [localLog.fderiv_eq (𝕜 := ℝ), path₅ i, ← (facts₃ i).1]
    refine phase i sign j z (inside₅ i sign j here) ?_ late.le (ready i z.re ?_)
    · exact ReserveDraft.trackedPhase_past_readingCut B₃ B₅ reading ready₃ U start₅ i sign j z here
    · linarith [le_max_left ready₃ (max W.backstep (U + B₃.anchorFloor + W.backstep))]
  have ordinary₅ (i : ℕ) : (B₅.test i).ordinary = O.test Q.jetOrder i :=
    (facts₅ i).2.2.ordinary.trans ((facts₄ i).2.1.trans (T₃.ordinary i))
  have range₅ : PacketFamilyOrdinaryRange B₅ W.ordinary := by
    intro i sign j z here
    rw [show (B₅.test i).ordinary.value = (B₃.test i).ordinary.value by rw [ordinary₅ i, T₃.ordinary i]]
    exact range₃ i sign j z (inside₅ i sign j here).1
  -- the tests at the request
  let read := testsAtControls W B₅ range₅
  let B : ControlledPacketTests F b W ℕ := fullRoomWeakenFamily read fitQ.refines read.commonBound le_rfl
  let seed (i : ℕ) : PacketFlagEvaluation C (B.test i) := weakenFlag (flagAtControls W (range₅ i) (E₅ i)) fitQ.refines
  have domains (i : ℕ) (sign : Bool) (j : Fin m) :
      ((B.test i).geometry.room sign j).domain ⊆ ((B₅.test i).geometry.room sign j).domain :=
    fun _ here => (read.test i).weaken_domain_subset fitQ.refines here
  have start (i : ℕ) : (B.test i).geometry.commonStart = (B₅.test i).geometry.commonStart :=
    (B₅.test i).geometry_backstep.symm
  have startA (i : ℕ) : (A.test i).geometry.commonStart + max 0 (max enter wait) ≤ (B.test i).geometry.commonStart := by
    rw [start i]
    linarith [start₃ i, start₅ i]
  have firstStart (i : ℕ) : (A.test i).geometry.commonStart ≤ (B.test i).geometry.commonStart :=
    (le_add_of_nonneg_right (le_max_left _ _)).trans (startA i)
  have L : LaterTests joins A E B seed (delay₃ + delay₄ + d) :=
    ⟨L₅.path, firstStart, L₅.anchors, L₅.lifts, L₅.angles,
      fun i sign j here u late => L₅.contours i sign j here u ((start i).symm.trans_lt late)⟩
  refine ⟨power, delay₃ + delay₄ + d, B, seed, power2, powerK.trans Kp,
    ⟨L, ?_, ?_, ?_, ?_, ?_, path₅, fun i => ?_, fun i => ?_, fun i sign j => ?_, fun i sign j here z hz => ?_⟩, fun i => ?_⟩
  · refine T.of_later path₅ (fun i => ?_) (fun i => ?_)
    · change (B₅.test i).ordinary.weaken (le_max_left W.jetOrder W.taylorOrder) = _
      rw [ordinary₅ i]
      exact O.test_weaken _ i
    · rw [← (A.test i).geometry_backstep, ← (B.test i).geometry_backstep]
      exact firstStart i
  · obtain ⟨q, paid, inside⟩ := testsAtControls_angular range₅ angular₅
    exact ⟨q, fitQ.side.trans paid, fun i => (inside i).weaken fitQ.refines⟩
  · exact ordinaryTaylorOnFittedCut read fitQ.refines (le_max_right _ _)
  · change ∀ e ∈ B₅.threshold.comparisons, RateGapExpression e.1
    rw [read₃₅.threshold]
    exact rates₃
  · exact uniformHorizontalPhase_of_restriction phase₅ domains (fun _ => rfl) (fun _ _ _ _ _ => rfl)
  · have order := firstStart i
    rw [(A.test i).geometry_backstep, (B.test i).geometry_backstep] at order
    linarith
  · exact (facts₅ i).2.2.sidePower.trans (parameters i).2
  · exact (domains i sign j).trans ((inside₅ i sign j).trans (fun _ h => inside₃ i sign j h.1))
  · have here₅ := domains i sign j hz.1
    have past₅ : (B₅.test i).geometry.commonStart < z.re := ((B₅.test i).geometry.common_start sign j).symm.trans_lt here₅.1
    have past₄ : (B₄.test i).geometry.commonStart < z.re := by
      rw [(facts₅ i).2.2.start] at past₅
      linarith
    have pastA : (A.test i).geometry.commonStart < z.re := (L₄.starts i).trans_lt past₄
    refine ⟨inside₃ i sign j (inside₅ i sign j here₅).1, ?_⟩
    have margin : |signedHeight sign z - ((B₅.test i).geometry.room sign j).good z.re| <
      ((B₅.test i).geometry.room sign j).collarWidth z.re := hz.2
    rw [L₅.contours i sign j here z.re past₅, congrFun ((facts₅ i).2.2.rooms sign j).2.2.2.2.1 z.re,
      (widths i sign j z.re past₄).2, L₄.angles i j here, path₄ i] at margin
    exact margin.trans_le (width_le_collarWidth _ sign j pastA (by
      linarith [A.geometry_bound i, A.commonBound_positive,
        le_max_left (2 * A.commonBound) (max (2 * B₃.commonBound) (max 512 (96 * Real.exp 1)))]))
  · exact (add_le_add_right ((le_max_right enter wait).trans (le_max_right _ _)) _).trans (startA i)

set_option maxHeartbeats 4000000 in
/-- Every later request is served on tracked tests, with rooms inside the earlier ones and one phase bound on them. The
values of the earlier tests lie in the ordinary room of the request after one common delay.
Source: `02-flags.tex:352–364,389–407,581–634,659–697`; `03-separation.tex:43–54,91–112,142–147,191–205,1335–1392`;
`04-calculus.tex:34–77,95–158,223–241`. -/
theorem Tracked.later (S : RoomService V near) (anchors : PacketRegimeWitness C₀) (T : Tracked V near A O box)
    (forward : A.UniformClockFreeThresholds) (angular : A.InAngularRooms) (E : ∀ i, PacketFlagEvaluation C (A.test i))
    (lifts : ∀ i, (E i).lift = V.mark (A.test i).path.freeLog) {p : ℝ} (large : 2 < p) (high : p ≤ V.power)
    (powers : ∀ i, p ≤ (A.test i).geometry.sidePower) {joins : Finset (Fin m)} (shorter : R.backstep < W.backstep)
    (held : ∀ i j, j ∈ joins → (A.test i).geometry.epsilon j ≤ W.maximumJoinEpsilon j)
    (bound : ℕ) (jet : W.jetOrder ≤ bound) (taylor : W.taylorOrder ≤ bound)
    (below : ∀ j, W.maximumJoinEpsilon j ≤ S.ceiling bound j) {growth : PacketRequest m n k b → ℝ} (P : ScalarAnswers V.carrier C growth) (a : P.Answer)
    (word : [] ∈ (P.working a).derivatives) (fit : ControlFit (P.working a) W)
    (room : W.ordinary.larger ⊆ (P.working a).ordinary.larger) {enter : ℝ}
    (values : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      (A.test i).geometry.commonStart + enter ≤ z.re → O.value i z ∈ W.ordinary.larger) (wait : ℝ) :
    ∃ (power delay : ℝ) (B : ControlledPacketTests F b W ℕ) (seed : ∀ i, PacketFlagEvaluation C (B.test i)),
      2 < power ∧ power < p ∧ LaterTracked V near O box joins A E delay power B seed ∧
        ∀ i, (A.test i).geometry.commonStart + wait ≤ (B.test i).geometry.commonStart :=
  T.later_with_phase S anchors forward angular E lifts large high powers shorter held bound jet taylor below
    (horizontalPhase_belowSide P a word) fit room values wait

#print axioms Tracked.later_with_phase
#print axioms Tracked.later

end Hilbert16.CleanRoom.JointGrowth
