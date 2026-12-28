import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LeftSlackOneFamily
import Hilbert16.CleanRoom.Calculus.PreparedPersistentRateThreshold
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ThinnerRooms
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.Tools.JointLawServedLift
import Hilbert16.CleanRoom.Tools.JointLawThinReplies
import Hilbert16.CleanRoom.Tools.JointLawThinnerRooms
import Hilbert16.RequestRooms.AngularRooms
/-! # A carried family with thin first rooms and a left slack

A carried family in the angular rooms, with the consecutive floor ready after its common starts, has a left slack. If the
depth of a chart is positive at the real inputs of its members after the anchors of their paths, at the columns where one
common far threshold is ready, the first rooms of the members can be cut below the real ray to the thin bound of that depth
and of the reciprocal of the first rate, from the first persistent column of that threshold on. The cut keeps the paths,
the ordinary tests, the working anchors, the starts, the sides, the upper edges, the side widths and the buffer powers, so
the family stays carried and in the angular rooms; every point of a room at height at least zero stays in its room.
Source: `02-flags.tex:305–336,581–634`; `03-separation.tex:91–147,276–277`; `04-calculus.tex:46–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- A family with the consecutive floor ready after its common starts has a left slack, for a signature with the block
shape. Source: `02-flags.tex:305–336`; `04-calculus.tex:46–77`. -/
theorem leftSlack_of_floor (shape : LeftSlack.BlockShape F) (A : ControlledPacketTests F b R ι)
    (floor : ∀ i v, (A.test i).geometry.commonStart < v →
      (Hilbert16.CleanRoom.LeftSlack.consecutiveFloor m).Ready (A.test i).path v) :
    LeftSlack A := fun far common _ c0 short =>
  Hilbert16.CleanRoom.LeftSlack.far_ready_before short
    (Hilbert16.CleanRoom.LeftSlack.back_consecutive shape c0.le short floor) far common

set_option maxHeartbeats 1000000 in
/-- A carried family in the angular rooms, with buffers above eight and the consecutive floor ready after its common starts,
whose real inputs have positive depth after the anchors of the paths where one common far threshold is ready, has a family
on the same paths, ordinary tests and working anchors, with smaller rooms which keep every point at height at least zero,
the same starts, sides and upper edges, carried and in the angular rooms, with a left slack and thin first rooms.
Source: `02-flags.tex:305–336,581–634`; `03-separation.tex:91–147,276–277`; `04-calculus.tex:46–77`. -/
theorem exists_liftThinFamily {Tag' : Type} {K : PacketCore Tag' F n b} (depth : RayDepth K)
    {room : Set (Space (n + k))} {background : Space (n + k) → Space m} {sidePower : ℝ}
    (shape : LeftSlack.BlockShape F) (A : ControlledPacketTests F b R ι) (angular : A.InAngularRooms)
    (carried : CarriedFamily room background sidePower A) (buffers : ∀ i, 9 ≤ (A.test i).geometry.bufferPower)
    (floor : ∀ i v, (A.test i).geometry.commonStart < v →
      (Hilbert16.CleanRoom.LeftSlack.consecutiveFloor m).Ready (A.test i).path v)
    {Θ : RateThreshold m} (common : CommonFar A Θ)
    (positive : ∀ i u, (A.test i).path.anchor ≤ u → (A.test i).geometry.commonStart < u → Θ.Ready (A.test i).path u →
      0 < depth.value (A.test i).path.freeLog u (packetRealSourcePath (A.test i) u)) :
    ∃ A' : ControlledPacketTests F b R ι,
      (∀ i, (A'.test i).path = (A.test i).path ∧ (A'.test i).ordinary = (A.test i).ordinary ∧
        (A'.test i).workingAnchor = (A.test i).workingAnchor ∧
        (A'.test i).geometry.commonStart = (A.test i).geometry.commonStart) ∧
      A'.threshold = A.threshold ∧
      (∀ i sign j, ((A'.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain) ∧
      (∀ i sign j (z : ℂ), z ∈ ((A.test i).geometry.room sign j).domain → 0 ≤ signedHeight sign z →
        z ∈ ((A'.test i).geometry.room sign j).domain) ∧
      (∀ i sign j, ((A'.test i).geometry.room sign j).side = ((A.test i).geometry.room sign j).side ∧
        ((A'.test i).geometry.room sign j).upper = ((A.test i).geometry.room sign j).upper) ∧
      CarriedFamily room background sidePower A' ∧ A'.InAngularRooms ∧ SlackThinRooms depth A' ∧
      (SlowForward A → SlowForward A') := by
  classical
  -- the first persistent column of the threshold, and the thin depth read from it on
  obtain ⟨Kp, commonKp, persistent⟩ := common.first_persistent_column
  choose c _cutC _readyC leastC persistC using persistent
  let first (i : ι) : Fin m := ⟨0, (A.test i).path.smallestNode.pos⟩
  let τ (i : ι) : ℝ := max (A.test i).path.anchor (c i)
  let δ (i : ι) (u : ℝ) : ℝ := min (1 / (A.test i).path.rate (first i) u)
    (depth.value (A.test i).path.freeLog (max u (τ i)) (packetRealSourcePath (A.test i) (max u (τ i)))) /
      (1 + Real.exp u)
  have began (i : ι) (sign : Bool) (j : Fin m) {u : ℝ} (late : (A.test i).geometry.commonStart < u) :
      ((A.test i).geometry.room sign j).start < u := by
    rw [(A.test i).geometry.common_start]
    exact late
  have past (i : ι) {u : ℝ} (late : (A.test i).geometry.commonStart < u) :
      (A.test i).workingAnchor - R.backstep < u := by
    rw [← (A.test i).geometry_backstep]
    exact late
  have rate (i : ι) {u : ℝ} (late : (A.test i).geometry.commonStart < u) : 0 < (A.test i).path.rate (first i) u :=
    (A.test i).geometry.rates_positive true (first i) u (began i true (first i) late)
  have deep (i : ι) {u : ℝ} (late : (A.test i).geometry.commonStart < u) :
      0 < depth.value (A.test i).path.freeLog (max u (τ i)) (packetRealSourcePath (A.test i) (max u (τ i))) :=
    positive i _ ((le_max_left _ _).trans (le_max_right _ _)) (late.trans_le (le_max_left _ _))
      (persistC i _ ((le_max_right _ _).trans (le_max_right _ _))).2
  have positiveδ (i : ι) (u : ℝ) (late : (A.test i).geometry.commonStart < u) : 0 < δ i u :=
    div_pos (lt_min (one_div_pos.mpr (rate i late)) (deep i late)) (by positivity)
  have continuousδ (i : ι) : ContinuousOn (δ i) (Ioi (A.test i).geometry.commonStart) := by
    have speed : Continuous ((A.test i).path.rate (first i)) :=
      ((A.test i).path.referenceLog_smooth (first i)).continuous_deriv (by simp)
    have inverse : ContinuousOn (fun u => 1 / (A.test i).path.rate (first i) u)
        (Ioi (A.test i).geometry.commonStart) :=
      continuousOn_const.div speed.continuousOn fun u late => (rate i late).ne'
    have value : ContinuousOn (fun u => depth.value (A.test i).path.freeLog (max u (τ i))
        (packetRealSourcePath (A.test i) (max u (τ i)))) (Ioi (A.test i).geometry.commonStart) :=
      (depth_continuousOn depth (A.test i) (carried.tunedRules i)).comp (continuous_id.max continuous_const).continuousOn
        fun u late => show _ < max u (τ i) from (past i late).trans_le (le_max_left _ _)
    refine isOpen_Ioi.continuousOn_iff.mpr fun u late => ?_
    have near : Ioi (A.test i).geometry.commonStart ∈ 𝓝 u := Ioi_mem_nhds late
    exact ((inverse.continuousAt near).min (value.continuousAt near)).div
      (continuous_const.add Real.continuous_exp).continuousAt (by positivity)
  -- the cut of the first rooms at the member's own buffer power
  choose G cut using fun i => exists_bufferedRooms (A.test i).geometry (power := (A.test i).geometry.bufferPower) le_rfl
    (rayEdge_continuous (continuousδ i) (positiveδ i)) fun u late => (rayEdge_bounds (positiveδ i) late).1
  obtain ⟨B, tests, threshold⟩ := exists_thinnerFamily A (top := A.bufferBound) A.buffer_bound G fun i => (cut i).sub
  have startG (i : ι) (sign : Bool) (j : Fin m) :
      ((G i).room sign j).start = ((A.test i).geometry.room sign j).start := by
    rw [(G i).common_start, (cut i).sub.start, (A.test i).geometry.common_start]
  have inside (i : ι) (sign : Bool) (j : Fin m) :
      ((B.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain := by
    rw [tests i]
    exact (cut i).sub.domains sign j
  have keeps (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (here : z ∈ ((A.test i).geometry.room sign j).domain)
      (height : 0 ≤ signedHeight sign z) : z ∈ ((B.test i).geometry.room sign j).domain := by
    rw [tests i]
    change z ∈ ((G i).room sign j).domain
    by_cases zero : j.val = 0
    · obtain ⟨started, low, high⟩ := here
      have late : (A.test i).geometry.commonStart < z.re := by
        rw [← (A.test i).geometry.common_start sign j]
        exact started
      refine ⟨by rw [startG]; exact started, ?_, by rw [(cut i).upper]; exact high⟩
      rw [(cut i).sub.first sign j zero z.re]
      exact max_lt low ((rayEdge_bounds (positiveδ i) late).1.trans_le height)
    · rw [(cut i).later sign j (Nat.pos_of_ne_zero zero)]
      exact here
  have taylorB : Nonempty (OrdinaryTaylorControl B R.taylorOrder) := by
    obtain ⟨T⟩ := carried.taylor
    unfold OrdinaryTaylorControl
    rw [show B.test = fun i => testWithThinnerRooms (A.test i) (cut i).sub from funext tests]
    exact ⟨{ T with
      comparison := fun i sign band j u v hz late =>
        T.comparison i sign band j u v ((cut i).sub.domains sign band hz) late }⟩
  have carriedB : CarriedFamily room background sidePower B := {
    tuned := fun i => by rw [tests i]; exact carried.tuned i
    side_power := fun i => by
      rw [tests i]
      change (G i).sidePower ≤ sidePower
      rw [(cut i).sub.sidePower]
      exact carried.side_power i
    references := fun i t late => by
      rw [tests i] at late ⊢
      exact carried.references i t late
    taylor := taylorB }
  have angularB : B.InAngularRooms := by
    obtain ⟨p, large, rooms⟩ := angular
    refine ⟨p, large, fun i => ?_⟩
    rw [tests i]
    obtain ⟨eps, weight, outer, power, firstLow⟩ := rooms i
    have s := (cut i).sub
    refine ⟨fun j => ?_, ?_, fun sign j u late => ?_, ?_, fun sign j zero u late => ?_⟩
    · change (G i).epsilon j = _
      rw [s.epsilon]
      exact eps j
    · change (G i).sideWeight = _
      rw [s.sideWeight]
      exact weight
    · change ((G i).room sign j).start < u at late
      rw [startG] at late
      change ((G i).room sign j).upper u ≤ ((G i).room sign j).side u + 2 * ((G i).room sign j).sideWidth u ∧
        ((G i).room sign j).sideWidth u ≤
          2 / ((G i).constant * (A.test i).path.rate j u * (1 + (A.test i).path.referenceLog j u) ^ (G i).bufferPower)
      rw [(cut i).upper, s.side, (cut i).sideWidth, s.constant, s.bufferPower]
      exact outer sign j u late
    · change (G i).sidePower + 2 ≤ (G i).bufferPower
      rw [s.sidePower, s.bufferPower]
      exact power
    · change ((G i).room sign j).start < u at late
      rw [startG] at late
      change -(1 / (A.test i).path.rate j u) ≤ ((G i).room sign j).lower u
      rw [s.first sign j zero u]
      exact (firstLow sign j zero u late).trans (le_max_left _ _)
  have startB (i : ι) : (B.test i).geometry.commonStart = (A.test i).geometry.commonStart := by
    rw [tests i]
    exact (cut i).sub.start
  have floorB (i : ι) (v : ℝ) (late : (B.test i).geometry.commonStart < v) :
      (Hilbert16.CleanRoom.LeftSlack.consecutiveFloor m).Ready (B.test i).path v := by
    rw [startB i] at late
    rw [tests i]
    exact floor i v late
  have thinB : SlackThinRooms depth B := by
    refine ⟨fun i => ?_, leftSlack_of_floor shape B floorB, Kp, fun e held => commonKp e held,
      fun i sign j zero u anchorU working readyU => ?_⟩
    · rw [tests i]
      change 9 ≤ (G i).bufferPower
      rw [(cut i).sub.bufferPower]
      exact buffers i
    · have late := (B.test i).commonStart_lt_workingAnchor.trans_le working
      rw [startB i] at late
      rw [tests i] at anchorU readyU ⊢
      change (A.test i).path.anchor ≤ u at anchorU
      change Kp.Ready (A.test i).path u at readyU
      change -(min (1 / (A.test i).path.rate j u)
        (depth.value (A.test i).path.freeLog u (packetRealSourcePath (A.test i) u)) / (1 + Real.exp u)) ≤
          ((G i).room sign j).lower u
      have same : j = first i := Fin.ext zero
      subst same
      have τle : τ i ≤ u := max_le anchorU (leastC i u (past i late).le readyU)
      rw [(cut i).sub.first sign (first i) zero u]
      have h := (rayEdge_bounds (positiveδ i) late).2
      change -(min (1 / (A.test i).path.rate (first i) u) (depth.value (A.test i).path.freeLog (max u (τ i))
        (packetRealSourcePath (A.test i) (max u (τ i)))) / (1 + Real.exp u)) ≤ _ at h
      rw [max_eq_left τle] at h
      exact h.trans (le_max_right _ _)
  refine ⟨B, fun i => ⟨by rw [tests i]; rfl, by rw [tests i]; rfl, by rw [tests i]; rfl, startB i⟩, threshold, inside,
    keeps, fun i sign j => ⟨by rw [tests i]; exact (cut i).sub.side sign j, by rw [tests i]; exact (cut i).upper sign j⟩,
    carriedB, angularB, thinB, fun slow => ?_⟩
  obtain ⟨μ, bound⟩ := slow
  refine ⟨μ, fun i j a pos high u late => ?_⟩
  rw [tests i] at late ⊢
  exact bound i j a pos high u late

#print axioms leftSlack_of_floor
#print axioms exists_liftThinFamily

end Hilbert16.CleanRoom.JointGrowth
