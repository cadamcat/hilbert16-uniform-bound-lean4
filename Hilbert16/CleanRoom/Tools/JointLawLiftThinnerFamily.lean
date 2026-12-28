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
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.PreparedPersistentRateThreshold
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ThinnerRooms
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.Tools.JointLawLiftThinFamily
import Hilbert16.CleanRoom.Tools.JointLawServedLift
import Hilbert16.CleanRoom.Tools.JointLawThinReplies
import Hilbert16.CleanRoom.Tools.JointLawThinnerRooms
import Hilbert16.RequestRooms.AngularRooms
/-! # A carried family with thinner rooms, buffers above eight and thin first rooms

The thin edge of the first rooms of a carried family is read from the first persistent column of a common far threshold at
which the depth of a chart is positive. Cutting the first rooms to that edge and thinning all rooms over their sides to
the buffer power nine keeps the paths, the ordinary tests, the working anchors, the starts, the good contours, the collars
and the sides; the family stays carried and in the angular rooms, gets a left slack from the floor, buffers above eight and
thin first rooms, and keeps every point of a room at height between zero and the side of its band. The upper edges do not
rise. Source: `02-flags.tex:305–336,581–634`; `03-separation.tex:91–147,276–277`; `04-calculus.tex:46–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

private theorem signedHeight_atHeight (sign : Bool) (u v : ℝ) : signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

private theorem atHeight_re (sign : Bool) (u v : ℝ) : (atHeight sign u v).re = u := by
  simp [atHeight]

/-- The thin edge of the first rooms of a carried family: a continuous edge below the real ray after the common starts,
at least minus the thin bound of the depth and of the first rate after the working anchors where one more common far
threshold is ready. The depth is read only after the working anchors. Source: `02-flags.tex:581–634`; `03-separation.tex:276–277`; `04-calculus.tex:46–77`. -/
theorem exists_thinEdge {Tag' : Type} {K : PacketCore Tag' F n b} (depth : RayDepth K)
    {room : Set (Space (n + k))} {background : Space (n + k) → Space m} {sidePower : ℝ}
    (A : ControlledPacketTests F b R ι) (carried : CarriedFamily room background sidePower A)
    {Θ : RateThreshold m} (common : CommonFar A Θ)
    (positive : ∀ i u, (A.test i).workingAnchor ≤ u → Θ.Ready (A.test i).path u →
      0 < depth.value (A.test i).path.freeLog u (packetRealSourcePath (A.test i) u)) :
    ∃ (edge : ι → ℝ → ℝ) (Kp : RateThreshold m), (∀ i, Continuous (edge i)) ∧
      (∀ i u, (A.test i).geometry.commonStart < u → edge i u < 0) ∧ CommonFar A Kp ∧
      ∀ i (j : Fin m), j.val = 0 → ∀ u, (A.test i).workingAnchor ≤ u → Kp.Ready (A.test i).path u →
        -(min (1 / (A.test i).path.rate j u)
          (depth.value (A.test i).path.freeLog u (packetRealSourcePath (A.test i) u)) / (1 + Real.exp u)) ≤ edge i u := by
  classical
  obtain ⟨Kp, commonKp, persistent⟩ := common.first_persistent_column
  choose c _cutC _readyC leastC persistC using persistent
  let first (i : ι) : Fin m := ⟨0, (A.test i).path.smallestNode.pos⟩
  let τ (i : ι) : ℝ := max (A.test i).workingAnchor (c i)
  let δ (i : ι) (u : ℝ) : ℝ := min (1 / (A.test i).path.rate (first i) u)
    (depth.value (A.test i).path.freeLog (max u (τ i)) (packetRealSourcePath (A.test i) (max u (τ i)))) /
      (1 + Real.exp u)
  have past (i : ι) {u : ℝ} (late : (A.test i).geometry.commonStart < u) :
      (A.test i).workingAnchor - R.backstep < u := by
    rw [← (A.test i).geometry_backstep]
    exact late
  have rate (i : ι) {u : ℝ} (late : (A.test i).geometry.commonStart < u) : 0 < (A.test i).path.rate (first i) u :=
    (A.test i).geometry.rates_positive true (first i) u (by rw [(A.test i).geometry.common_start]; exact late)
  have deep (i : ι) {u : ℝ} (_late : (A.test i).geometry.commonStart < u) :
      0 < depth.value (A.test i).path.freeLog (max u (τ i)) (packetRealSourcePath (A.test i) (max u (τ i))) :=
    positive i _ ((le_max_left _ _).trans (le_max_right _ _))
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
  refine ⟨fun i => rayEdge (A.test i).geometry.commonStart (δ i), Kp,
    fun i => rayEdge_continuous (continuousδ i) (positiveδ i), fun i u late => (rayEdge_bounds (positiveδ i) late).1,
    commonKp, fun i j zero u working readyU => ?_⟩
  have late := (A.test i).commonStart_lt_workingAnchor.trans_le working
  have same : j = first i := Fin.ext zero
  subst same
  have τle : τ i ≤ u := max_le working (leastC i u (past i late).le readyU)
  have h := (rayEdge_bounds (positiveδ i) late).2
  change -(min (1 / (A.test i).path.rate (first i) u) (depth.value (A.test i).path.freeLog (max u (τ i))
    (packetRealSourcePath (A.test i) (max u (τ i)))) / (1 + Real.exp u)) ≤ _ at h
  rw [max_eq_left τle] at h
  exact h

/-- The clauses of the angular rooms which do not read the geometric constant: one side parameter, at least the
request's, and one join angle at each level, the buffer power at least the side power plus two, and the first band
reaching below the real ray only within angular height `1/Λ_0`. The bound of the side widths, which reads the constant,
is left out. Source: `04-calculus.tex:36–37,46–52`; `03-separation.tex:36–43,120–124,138–140`; `02-flags.tex:581–634`. -/
def AngularRoomsBesideWidths (A : ControlledPacketTests F b R ι) : Prop :=
  ∃ p : AngularParameters m, R.minimumSideWeight ≤ p.side ∧ ∀ i,
    (∀ j, (A.test i).geometry.epsilon j = p.epsilon j) ∧ (A.test i).geometry.sideWeight = p.side ∧
    (A.test i).geometry.sidePower + 2 ≤ (A.test i).geometry.bufferPower ∧
    ∀ sign (j : Fin m), j.val = 0 → ∀ u, ((A.test i).geometry.room sign j).start < u →
      -(1 / (A.test i).path.rate j u) ≤ ((A.test i).geometry.room sign j).lower u

theorem angularRoomsBesideWidths_of_inAngularRooms {A : ControlledPacketTests F b R ι} (angular : A.InAngularRooms) :
    AngularRoomsBesideWidths A := by
  obtain ⟨p, large, rooms⟩ := angular
  exact ⟨p, large, fun i => let ⟨eps, weight, _, power, first⟩ := rooms i; ⟨eps, weight, power, first⟩⟩

set_option maxHeartbeats 1000000 in
/-- A carried family in the angular rooms but for the bound of the side widths, with the consecutive floor ready after
its common starts, whose real inputs
have positive depth after the working anchors where one common far threshold is ready, has a family on the same
paths, ordinary tests and working anchors, with smaller rooms and the same starts and sides, upper edges which do not rise,
carried and in the angular rooms, with buffers above eight, a left slack and thin first rooms, which keeps every point of
a room at height between zero and the side of its band.
Source: `02-flags.tex:305–336,581–634`; `03-separation.tex:91–147,115–117,276–277`; `04-calculus.tex:46–77`. -/
theorem exists_liftThinnerFamily {Tag' : Type} {K : PacketCore Tag' F n b} (depth : RayDepth K)
    {room : Set (Space (n + k))} {background : Space (n + k) → Space m} {sidePower : ℝ}
    (shape : LeftSlack.BlockShape F) (A : ControlledPacketTests F b R ι) (angular : AngularRoomsBesideWidths A)
    (carried : CarriedFamily room background sidePower A)
    (floor : ∀ i v, (A.test i).geometry.commonStart < v →
      (Hilbert16.CleanRoom.LeftSlack.consecutiveFloor m).Ready (A.test i).path v)
    {Θ : RateThreshold m} (common : CommonFar A Θ)
    (positive : ∀ i u, (A.test i).workingAnchor ≤ u → Θ.Ready (A.test i).path u →
      0 < depth.value (A.test i).path.freeLog u (packetRealSourcePath (A.test i) u)) :
    ∃ A' : ControlledPacketTests F b R ι,
      (∀ i, (A'.test i).path = (A.test i).path ∧ (A'.test i).ordinary = (A.test i).ordinary ∧
        (A'.test i).workingAnchor = (A.test i).workingAnchor ∧
        (A'.test i).geometry.commonStart = (A.test i).geometry.commonStart) ∧
      A'.threshold = A.threshold ∧
      (∀ i sign j, ((A'.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain) ∧
      (∀ i sign j (z : ℂ), z ∈ ((A.test i).geometry.room sign j).domain → 0 ≤ signedHeight sign z →
        signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re →
        z ∈ ((A'.test i).geometry.room sign j).domain) ∧
      (∀ i sign j, ((A'.test i).geometry.room sign j).side = ((A.test i).geometry.room sign j).side) ∧
      (∀ i sign j u, (A.test i).geometry.commonStart < u →
        ((A'.test i).geometry.room sign j).upper u ≤ ((A.test i).geometry.room sign j).upper u) ∧
      CarriedFamily room background sidePower A' ∧ A'.InAngularRooms ∧ SlackThinRooms depth A' ∧
      (SlowForward A → SlowForward A') := by
  classical
  obtain ⟨edge, Kp, edgeContinuous, edgeBelow, commonKp, edgeThin⟩ := exists_thinEdge depth A carried common positive
  let power (i : ι) : ℕ := max (A.test i).geometry.bufferPower 9
  choose G cut using fun i => exists_thinnerRooms (A.test i).geometry (power := power i) (le_max_left _ _)
    (edgeContinuous i) (edgeBelow i)
  obtain ⟨B, tests, threshold⟩ := exists_thinnerFamily A (top := max A.bufferBound 9)
    (fun i => max_le_max (A.buffer_bound i) le_rfl) G fun i => (cut i).toSubRooms
  have began (i : ι) (sign : Bool) (j : Fin m) {u : ℝ} (late : (A.test i).geometry.commonStart < u) :
      ((A.test i).geometry.room sign j).start < u := by
    rw [(A.test i).geometry.common_start]
    exact late
  have startG (i : ι) (sign : Bool) (j : Fin m) :
      ((G i).room sign j).start = ((A.test i).geometry.room sign j).start := by
    rw [(G i).common_start, (cut i).start, (A.test i).geometry.common_start]
  have inside (i : ι) (sign : Bool) (j : Fin m) :
      ((B.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain := by
    rw [tests i]
    exact (cut i).domains sign j
  have keeps (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (here : z ∈ ((A.test i).geometry.room sign j).domain)
      (height : 0 ≤ signedHeight sign z) (low : signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re) :
      z ∈ ((B.test i).geometry.room sign j).domain := by
    rw [tests i]
    change z ∈ ((G i).room sign j).domain
    obtain ⟨started, lowZ, _⟩ := here
    have late : (A.test i).geometry.commonStart < z.re := by
      rw [← (A.test i).geometry.common_start sign j]
      exact started
    have lateG : (G i).commonStart < z.re := by rw [(cut i).start]; exact late
    have startedG : ((G i).room sign j).start < z.re := by rw [startG]; exact started
    refine ⟨startedG, ?_, ?_⟩
    · by_cases zero : j.val = 0
      · rw [(cut i).first sign j zero z.re]
        exact max_lt lowZ ((edgeBelow i z.re late).trans_le height)
      · have pos : 0 < j.val := Nat.pos_of_ne_zero zero
        rw [(G i).entering_boundary sign j pos z.re lateG, (cut i).good, (cut i).collarWidth,
          ← (A.test i).geometry.entering_boundary sign j pos z.re late]
        exact lowZ
    · have ordered := ((G i).room sign j).ordered z.re startedG
      have width := ((G i).room sign j).side_positive z.re startedG
      rw [(cut i).side] at ordered
      linarith [ordered.2.2]
  have upperLe (i : ι) (sign : Bool) (j : Fin m) (u : ℝ) (late : (A.test i).geometry.commonStart < u) :
      ((B.test i).geometry.room sign j).upper u ≤ ((A.test i).geometry.room sign j).upper u := by
    rw [tests i]
    change ((G i).room sign j).upper u ≤ _
    by_contra over
    push_neg at over
    have startedA : ((A.test i).geometry.room sign j).start < u := began i sign j late
    have startedG : ((G i).room sign j).start < u := by rw [startG]; exact startedA
    have orderedG := ((G i).room sign j).ordered u startedG
    have orderedA := ((A.test i).geometry.room sign j).ordered u startedA
    have collarA := ((A.test i).geometry.room sign j).collar_positive u startedA
    have widthA := ((A.test i).geometry.room sign j).side_positive u startedA
    rw [(cut i).good, (cut i).collarWidth] at orderedG
    have inG : atHeight sign u (((A.test i).geometry.room sign j).upper u) ∈ ((G i).room sign j).domain := by
      refine ⟨by rw [atHeight_re]; exact startedG, ?_, ?_⟩
      · rw [signedHeight_atHeight, atHeight_re]
        linarith [orderedG.1, orderedA.2.1, orderedA.2.2]
      · rw [signedHeight_atHeight, atHeight_re]
        exact over
    have inA := (cut i).domains sign j inG
    have top := inA.2.2
    rw [signedHeight_atHeight, atHeight_re] at top
    exact lt_irrefl _ top
  have taylorB : Nonempty (OrdinaryTaylorControl B R.taylorOrder) := by
    obtain ⟨T⟩ := carried.taylor
    unfold OrdinaryTaylorControl
    rw [show B.test = fun i => testWithThinnerRooms (A.test i) (cut i).toSubRooms from funext tests]
    exact ⟨{ T with
      comparison := fun i sign band j u v hz late =>
        T.comparison i sign band j u v ((cut i).domains sign band hz) late }⟩
  have carriedB : CarriedFamily room background sidePower B := {
    tuned := fun i => by rw [tests i]; exact carried.tuned i
    side_power := fun i => by
      rw [tests i]
      change (G i).sidePower ≤ sidePower
      rw [(cut i).sidePower]
      exact carried.side_power i
    references := fun i t late => by
      rw [tests i] at late ⊢
      exact carried.references i t late
    taylor := taylorB }
  have angularB : B.InAngularRooms := by
    obtain ⟨p, large, rooms⟩ := angular
    refine ⟨p, large, fun i => ?_⟩
    rw [tests i]
    obtain ⟨eps, weight, power', firstLow⟩ := rooms i
    have s := cut i
    refine ⟨fun j => ?_, ?_, fun sign j u late => ?_, ?_, fun sign j zero u late => ?_⟩
    · change (G i).epsilon j = _
      rw [s.epsilon]
      exact eps j
    · change (G i).sideWeight = _
      rw [s.sideWeight]
      exact weight
    · change ((G i).room sign j).start < u at late
      have lateG : (G i).commonStart < u := by rw [← (G i).common_start sign j]; exact late
      exact s.outer sign j u lateG
    · change (G i).sidePower + 2 ≤ ((G i).bufferPower : ℝ)
      rw [s.sidePower, s.bufferPower]
      exact power'.trans (Nat.cast_le.mpr (le_max_left _ _))
    · change ((G i).room sign j).start < u at late
      rw [startG] at late
      change -(1 / (A.test i).path.rate j u) ≤ ((G i).room sign j).lower u
      rw [s.first sign j zero u]
      exact (firstLow sign j zero u late).trans (le_max_left _ _)
  have startB (i : ι) : (B.test i).geometry.commonStart = (A.test i).geometry.commonStart := by
    rw [tests i]
    exact (cut i).start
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
      rw [(cut i).bufferPower]
      exact le_max_right _ _
    · rw [tests i] at working readyU ⊢
      change (A.test i).workingAnchor ≤ u at working
      change Kp.Ready (A.test i).path u at readyU
      change -(min (1 / (A.test i).path.rate j u)
        (depth.value (A.test i).path.freeLog u (packetRealSourcePath (A.test i) u)) / (1 + Real.exp u)) ≤
          ((G i).room sign j).lower u
      rw [(cut i).first sign j zero u]
      exact (edgeThin i j zero u working readyU).trans (le_max_right _ _)
  refine ⟨B, fun i => ⟨by rw [tests i]; rfl, by rw [tests i]; rfl, by rw [tests i]; rfl, startB i⟩, threshold, inside,
    keeps, fun i sign j => by rw [tests i]; exact (cut i).side sign j, upperLe, carriedB, angularB, thinB,
    fun slow => ?_⟩
  obtain ⟨μ, bound⟩ := slow
  refine ⟨μ, fun i j a pos high u late => ?_⟩
  rw [tests i] at late ⊢
  exact bound i j a pos high u late

#print axioms exists_thinEdge
#print axioms exists_liftThinnerFamily

end Hilbert16.CleanRoom.JointGrowth
