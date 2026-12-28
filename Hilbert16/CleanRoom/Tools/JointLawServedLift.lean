import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AngularSampleHeights
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawBoundedRoomRays
import Hilbert16.CleanRoom.Tools.JointLawColumnAgreement
import Hilbert16.CleanRoom.Tools.JointLawComplexTargetStrips
import Hilbert16.CleanRoom.Tools.JointLawEarlyTargetStrips
import Hilbert16.CleanRoom.Tools.JointLawGrowthReaders
import Hilbert16.CleanRoom.Tools.JointLawLiftBands
import Hilbert16.CleanRoom.Tools.JointLawRebasedFamily
import Hilbert16.CleanRoom.Tools.JointLawRoomsAtColumns
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawServedLiftFamily
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.RequestRooms.AngularRooms
/-! # Lifts of a family with a left slack and thin first rooms through served tests

A carried family explicit from its cuts, in the angular rooms, one of whose thresholds pays every common far threshold a
fixed step earlier, whose first rooms are thin past the anchors of its paths where a common far threshold is ready, and
whose buffers are above eight, is lifted at its far complex points by served tests of an answer. The strip tests take the ordinary
values of the members at the points and their real jets at the columns, and start more than one backstep of the answer
before the points; a room service serves the answer along their far real rays at the columns of the points, and the left
slack makes the served tests start exactly one backstep of the answer before the points, so their working anchors are the
columns, the anchors of the paths included. All admissible points are served at once, so the controls and the threshold
are chosen before the points. At each point the served test has the logarithms and the rates of the member, and its rooms
hold the point in every band of the member.
Source: `02-flags.tex:288–364,581–697`; `03-separation.tex:78–112,191–205,1211–1218`;
`04-calculus.tex:34–77,223–241,663–713,751–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Metric Hilbert16.Blueprint
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart C} {near : Set (ComplexSpace n)}

/-- One threshold of a family pays a given common far threshold a given step shorter than the backstep earlier, at every
column after the working anchors. Source: `02-flags.tex:288–336,366–387`; `04-calculus.tex:46–77,663–713`. -/
def LeftSlack {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) : Prop :=
  ∀ far : RateThreshold m, CommonFar A far → ∀ c : ℝ, 0 < c → c < R.backstep → ∃ H : RateThreshold m, CommonFar A H ∧
    ∀ i u, (A.test i).workingAnchor ≤ u → H.Ready (A.test i).path u → far.Ready (A.test i).path (u - c)

/-- A family with a left slack whose first rooms are thin after the anchors of its paths and its working anchors where a
common far threshold is ready, with buffers above eight.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–112,276–277`; `04-calculus.tex:46–77`. -/
structure SlackThinRooms {K : PacketCore Tag F n b} (depth : RayDepth K) {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) : Prop where
  buffers : ∀ i, 9 ≤ (A.test i).geometry.bufferPower
  slack : LeftSlack A
  thin : ∃ Θ : RateThreshold m, CommonFar A Θ ∧ ∀ i sign (j : Fin m), j.val = 0 → ∀ u, (A.test i).path.anchor ≤ u →
    (A.test i).workingAnchor ≤ u → Θ.Ready (A.test i).path u → -(min (1 / (A.test i).path.rate j u) (depth.value (A.test i).path.freeLog u (packetRealSourcePath (A.test i) u)) /
      (1 + Real.exp u)) ≤ ((A.test i).geometry.room sign j).lower u

/-- The smaller part of an ordinary room with a thickening of its closure inside the larger part. -/
def innerRoom (room : OrdinaryRoom n b) : OrdinaryRoom n b where
  smaller := room.smaller
  larger := thickening (room.slack / 2) (closure room.smaller)
  smaller_open := room.smaller_open
  larger_open := isOpen_thickening
  smaller_convex := room.smaller_convex
  larger_convex := room.smaller_convex.closure.thickening _
  contains_germ := room.contains_germ
  compact_closure := room.compact_closure
  larger_compact_closure := (room.compact_closure.cthickening (r := room.slack / 2)).of_isClosed_subset isClosed_closure
    (closure_thickening_subset_cthickening _ _)
  closure_inside := self_subset_thickening (half_pos room.slack_positive) _
  slack := room.slack / 2
  slack_positive := half_pos room.slack_positive
  slack_ball := fun _ held => ball_subset_thickening held _

/-- The closure of the larger part of the inner room lies in the larger part of the room. -/
theorem innerRoom_box (room : OrdinaryRoom n b) : closure (innerRoom room).larger ⊆ room.larger := by
  intro y held
  have h := ((closure_thickening_subset_cthickening _ _).trans
    (cthickening_subset_thickening' room.slack_positive (half_lt_self room.slack_positive) _)) held
  obtain ⟨x, hx, close⟩ := mem_thickening_iff.mp h
  exact room.slack_ball x hx (mem_ball.mpr close)

private theorem rateGap_eval_at {e : RateExpression m} (shape : RateGapExpression e) {P Q : FreePath F} {u : ℝ}
    (same : ∀ l, Q.referenceLog l u = P.referenceLog l u ∧ Q.rate l u = P.rate l u) : e.eval Q u = e.eval P u := by
  rcases shape with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, _, rfl⟩ | ⟨i, j, _, rfl⟩ <;>
    simp only [RateExpression.eval, (same _).1, (same _).2]

private theorem realJet_zero_eq {f g : ℝ → ℝ} {u : ℝ}
    (h : realJet 0 (fun t => (f t : ℂ)) u = realJet 0 (fun t => (g t : ℂ)) u) : f u = g u := by
  rw [Hilbert16.ImplicitRoots.realJet_ofReal, Hilbert16.ImplicitRoots.realJet_ofReal] at h
  simpa using h

private theorem realJet_one_eq {f g : ℝ → ℝ} {u : ℝ}
    (h : realJet 1 (fun t => (f t : ℂ)) u = realJet 1 (fun t => (g t : ℂ)) u) : deriv f u = deriv g u := by
  rw [Hilbert16.ImplicitRoots.realJet_ofReal, Hilbert16.ImplicitRoots.realJet_ofReal] at h
  simpa [iteratedDeriv_one] using h

/-- The selected strip and its marked seed, before any scalar is read.
The path is explicit at the cut and the common side power is the
one fixed on the chart.
Source: `04-calculus.tex:34–77,223–241,663–713,751–817`. -/
def LiftAdmission (V : ServedChart C) (near : Set (ComplexSpace n)) {W : PacketRequest m n k b}
    {ι : Type} (B : ControlledPacketTests F b W ι) : Prop :=
  ∃ (O : StripTests n b ι) (box : Set (ComplexSpace n)), TrackedRays V near B O box ∧
    (∀ i, ∃ t, ExplicitPath (B.test i).path t) ∧
    (∀ i, ExplicitRulesTo (B.test i).path ((B.test i).workingAnchor - W.backstep)) ∧
    B.InAngularRooms ∧ Nonempty (OrdinaryTaylorControl B W.taylorOrder) ∧
    (∀ i, (B.test i).geometry.sidePower = V.power) ∧
    ∃ seed : ∀ i, PacketFlagEvaluation C (B.test i), ∀ i, (seed i).lift = V.mark (B.test i).path.freeLog

theorem LiftAdmission.read {growth : PacketRequest m n k b → ℝ} (P : ScalarAnswers V.carrier C growth)
    (a : P.Answer) {ι : Type} {B : ControlledPacketTests F b (P.working a) ι} (input : LiftAdmission V near B) :
    ∃ E : ∀ i, PacketEvaluation C (B.test i), Nonempty (DifferentiatedPacketBounds B E) ∧
      TrackedMembers V near growth B E := by
  obtain ⟨O, box, tracked, paths, rules, angular, taylor, power, seed, lifts⟩ := input
  obtain ⟨Y, eq, own, grows, _⟩ := TrackedRays.reply P a tracked rules angular taylor
    (fun i => (power i).le) seed lifts
  have held : TrackedMembers V near growth Y.family Y.evaluation :=
    ⟨⟨O, box, eq.symm ▸ tracked⟩, eq.symm ▸ paths, eq.symm ▸ rules, eq.symm ▸ angular,
      eq.symm ▸ taylor, own, ⟨V.power, V.room, le_rfl, fun i => (Y.side_power i).trans (power i)⟩, grows⟩
  have move : ∀ (A : ControlledPacketTests F b (P.working a) ι), Y.family = A →
      ∃ E : ∀ i, PacketEvaluation C (A.test i), Nonempty (DifferentiatedPacketBounds A E) ∧
        TrackedMembers V near growth A E := by
    rintro _ rfl
    exact ⟨Y.evaluation, ⟨Y.bounds⟩, held⟩
  exact move B eq

set_option maxHeartbeats 4000000 in
/-- A carried family explicit from its cuts, in the angular rooms with a left slack and thin first rooms, of a request
whose backstep is beyond a bound fixed with the answer, is lifted at its far complex points by served and tracked tests
of the answer, with the controls and the threshold chosen after a vanishing modulus and before the points, at points
where the real jets of positive order of the members are at most the modulus.
Source: `02-flags.tex:288–364,581–697`; `03-separation.tex:78–112,191–205,1211–1218`;
`04-calculus.tex:34–77,223–241,663–713,751–817`. -/
theorem exists_servedAdmissionLift (S : RoomService V near) {depth : RayDepth V.chart} (anchors : PacketRegimeWitness C₀) :
    ∃ jets₂ : ℕ, ∀ (W : PacketRequest m n k b) {jets₁ : ℕ},
      ServesRoomsOwn V.chart V.mark V.order V.power near depth jets₁ W →
      W.ordinary.larger ⊆ near → 10 ≤ W.taylorOrder →
      ∃ (side back : ℝ), W.backstep ≤ back ∧ ∀ {RQ : PacketRequest m n k b} {ι : Type}
        (A : ControlledPacketTests F b RQ ι),
        max jets₂ (2 * jets₁ + 2) ≤ RQ.jetOrder → max jets₂ (2 * jets₁ + 2) ≤ RQ.taylorOrder →
        side ≤ RQ.minimumSideWeight →
        (∀ j, 2 * RQ.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) → back < RQ.backstep →
        12 ≤ RQ.taylorOrder → V.Carries A → (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - RQ.backstep)) →
        A.InAngularRooms → SlackThinRooms depth A → ∀ μ : VanishingModulus,
        ∃ (K : ComplexPathLiftControl) (H : RateThreshold m),
          (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
          ∀ points : ι → ℂ, (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
            (∀ i, H.Ready (A.test i).path (points i).re) →
            (∀ i j e, 0 < e → e ≤ RQ.taylorOrder →
              ‖realJet e (fun u => ((A.test i).ordinary.real_reference u j : ℂ)) (points i).re‖ ≤ μ.value (points i).re) →
            (∀ i, (points i).im ≠ 0) →
            (∀ i, ∃ sign band, points i ∈ ((A.test i).geometry.room sign band).domain) →
            (∀ i, complexify ((A.test i).ordinary.real_reference (points i).re) ∈ W.ordinary.smaller) →
            ∃ B : ControlledPacketTests F b W ι, LiftAdmission V near B ∧
              B.commonBound ≤ K.constant ∧ (∀ L u, (B.smallJets L).value u ≤ (K.smallJets L).value u) ∧
              (∀ u, B.geometry_error.value u ≤ K.geometryError.value u) ∧
              (∀ i, (B.test i).geometry.polylogPower ≤ K.polylogPower) ∧
              (∀ i, (B.test i).geometry.bufferPower ≤ K.bufferPower) ∧
              ∀ i, (B.test i).path.freeLog = (A.test i).path.freeLog ∧ (B.test i).path.domain = univ ∧
                points i ∈ (B.test i).ordinary.domain ∧
                (B.test i).ordinary.value (points i) = (A.test i).ordinary.value (points i) ∧
                (∀ e ≤ RQ.taylorOrder - 2, ∀ j,
                  realJet e (fun u => ((B.test i).ordinary.real_reference u j : ℂ)) (points i).re =
                    realJet e (fun u => ((A.test i).ordinary.real_reference u j : ℂ)) (points i).re) ∧
                (B.test i).workingAnchor ≤ (points i).re ∧ B.threshold.Ready (B.test i).path (points i).re ∧
                (∀ sign j, points i ∈ ((A.test i).geometry.room sign j).domain →
                  points i ∈ ((B.test i).geometry.room sign j).domain) ∧
                (∀ (d : ℕ) (M : Fin d → Fin n → ℝ), (∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) →
                  ∀ z, OrdinaryConstraint b M ((B.test i).ordinary.value z)) ∧
                ∀ u : ℝ, (B.test i).ordinary.value u = complexify ((B.test i).ordinary.real_reference u) := by
  obtain ⟨jets₂, trackedW⟩ := exists_servedTrackedAdmissionWith S (depth := depth) anchors
  refine ⟨jets₂, fun W {jets₁} serves within orderW => ?_⟩
  obtain ⟨side, lead, gap, lead0, gap0, served⟩ := trackedW W serves within
  refine ⟨side, W.backstep + 2 * max lead gap, by have := le_max_left lead gap; linarith,
    fun {RQ} {ι} A jetQ taylorQ sideQ joinsQ backLead twelve carried explicit angular thin μ => ?_⟩
  have backQ : W.backstep < RQ.backstep := by have := le_max_left lead gap; linarith
  obtain ⟨H⟩ := carried.taylor
  have two : 2 ≤ RQ.taylorOrder := by omega
  -- the step below the gap between the backsteps
  let step : ℝ := (RQ.backstep - W.backstep) / 2
  have stepPos : 0 < step := half_pos (sub_pos.mpr backQ)
  have leadStep : lead < step := by
    change lead < (RQ.backstep - W.backstep) / 2
    have := le_max_left lead gap
    linarith
  have gapStep : gap < step := by
    change gap < (RQ.backstep - W.backstep) / 2
    have := le_max_right lead gap
    linarith
  have twoStep : RQ.backstep = W.backstep + 2 * step := by
    change RQ.backstep = W.backstep + 2 * ((RQ.backstep - W.backstep) / 2)
    ring
  have stepLt : W.backstep + step < RQ.backstep := by
    change W.backstep + (RQ.backstep - W.backstep) / 2 < RQ.backstep
    linarith
  have shiftPos : 0 < W.backstep + step := add_pos W.backstep_positive stepPos
  -- strip tests through all admissible points
  obtain ⟨back, least, backPos, -, leastPos, make⟩ :=
    controlledFamily_targetStrips_afterAt A H two (innerRoom W.ordinary)
  let Adm (p : ι × ℂ) : Prop := p.2.im ≠ 0 ∧ |p.2.im| ≤ least ∧
    (∃ sign band, p.2 ∈ ((A.test p.1).geometry.room sign band).domain) ∧
    complexify ((A.test p.1).ordinary.real_reference p.2.re) ∈ W.ordinary.smaller ∧
    (A.test p.1).workingAnchor ≤ p.2.re ∧ ∀ j e, 0 < e → e ≤ RQ.taylorOrder →
      ‖realJet e (fun u => ((A.test p.1).ordinary.real_reference u j : ℂ)) p.2.re‖ ≤ μ.value p.2.re
  let κ := {p : ι × ℂ // Adm p}
  obtain ⟨O, -, range, hits, stripJets, start, affine, -, slowAfterO⟩ := make κ
    (fun _ => W.backstep + step + gap) (fun _ => by linarith) (fun q => q.1.1) (fun q => q.1.2) (fun q => q.2.2.2.1.choose)
    (fun q => q.2.2.2.1.choose_spec.choose) (fun q => q.2.1) (fun q => q.2.2.1)
    (fun q => q.2.2.2.1.choose_spec.choose_spec) (fun q => q.2.2.2.2.1)
  -- the strips are slow after every start, with one modulus fixed before the points
  obtain ⟨afterO, -⟩ := slowAfterO μ (fun q j e positive high => q.2.2.2.2.2.2 j e positive high)
    ⟨A.angularHeightModulus, fun q =>
    A.angular_height_bound q.1.1 _ _ q.2.2.2.1.choose_spec.choose_spec⟩
  have slowO := afterO O.start
  -- the service at the admissible points
  let A' := A.reindex (fun q : κ => q.1.1)
  obtain ⟨far, common, D, Bu, seed, Dpos, tracked, rooms, taylor, paths, lifts, commonB, rays, refs, -, -, facts, rules, Es, commonEs,
    exact⟩ :=
    served A' jetQ taylorQ (fun q => explicit q.1.1) step leadStep O _
      (innerRoom W.ordinary).larger_compact_closure (innerRoom_box W.ordinary)
      (fun q _ hz => subset_closure (range q hz)) slowO
  obtain ⟨Hs₁, commonHs₁, slackHs₁⟩ := thin.slack Es (fun d held => commonEs d held) W.backstep
    W.backstep_positive backQ
  obtain ⟨Hs₂, commonHs₂, slackHs₂⟩ := thin.slack Es (fun d held => commonEs d held) (W.backstep + step)
    shiftPos stepLt
  -- the served threshold a history before the lower ends of the points
  obtain ⟨Hg, commonHg, slackHg⟩ := thin.slack far (fun d held => common d held) (W.backstep + step + gap)
    (by linarith) (by linarith)
  -- the controls and the threshold, before the points
  let K : ComplexPathLiftControl := ⟨Bu.commonBound, Bu.commonBound_positive, Bu.smallJets, Bu.geometry_error,
    Bu.polylogBound, Bu.bufferBound⟩
  let c : ℝ := max A.commonBound Bu.commonBound
  have cPos : 0 < c := lt_max_of_lt_left A.commonBound_positive
  let e : ℝ := ∑ j, W.maximumJoinEpsilon j
  obtain ⟨Hb, commonHb, bands⟩ := controlledFamily_bandsAt A angular thin.buffers (by omega) orderW (e := e) cPos
    (le_max_left _ _)
  obtain ⟨Ht, commonHt, thinFar⟩ := thin.thin
  obtain ⟨U₀, errorSmall⟩ := eventually_atTop.mp
    (Bu.geometry_error.tends_zero.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 100 by norm_num)))
  let floor : ℝ := max (Real.log (A.commonBound / least)) (max (Real.log D) U₀) + 1
  obtain ⟨clock, commonClock, clocked⟩ := exists_commonFar_clock A floor
  let Hth : RateThreshold m := ⟨clock.comparisons ++ Bu.threshold.comparisons ++ Hb.comparisons ++
    Hs₁.comparisons ++ Hs₂.comparisons ++ far.comparisons ++ Ht.comparisons ++ Hg.comparisons⟩
  refine ⟨K, Hth, fun d held => ?_, fun points anchorP readyP jetsP nonreal incident ordinaryP => ?_⟩
  · simp only [Hth, List.mem_append] at held
    rcases held with ((((((held | held) | held) | held) | held) | held) | held) | held
    · exact (commonClock d held).mem_threshold A
    · exact (commonB d held).mem_threshold A
    · exact (commonHb d held).mem_threshold A
    · exact (commonHs₁ d held).mem_threshold A
    · exact (commonHs₂ d held).mem_threshold A
    · exact (common d held).mem_threshold A
    · exact (commonHt d held).mem_threshold A
    · exact (commonHg d held).mem_threshold A
  -- the readiness at the points
  have part {G : RateThreshold m} (inside : ∀ d ∈ G.comparisons, d ∈ Hth.comparisons) (i : ι) :
      G.Ready (A.test i).path (points i).re := fun d held => readyP i d (inside d held)
  have readyClock (i : ι) : clock.Ready (A.test i).path (points i).re :=
    part (fun d held => by simp [Hth, held]) i
  have readyB (i : ι) : Bu.threshold.Ready (A.test i).path (points i).re :=
    part (fun d held => by simp [Hth, held]) i
  have readyHb (i : ι) : Hb.Ready (A.test i).path (points i).re :=
    part (fun d held => by simp [Hth, held]) i
  have readyHs₁ (i : ι) : Hs₁.Ready (A.test i).path (points i).re :=
    part (fun d held => by simp [Hth, held]) i
  have readyHs₂ (i : ι) : Hs₂.Ready (A.test i).path (points i).re :=
    part (fun d held => by simp [Hth, held]) i
  have readyFar (i : ι) : far.Ready (A.test i).path (points i).re :=
    part (fun d held => by simp [Hth, held]) i
  have readyHt (i : ι) : Ht.Ready (A.test i).path (points i).re :=
    part (fun d held => by simp [Hth, held]) i
  have readyHg (i : ι) : Hg.Ready (A.test i).path (points i).re :=
    part (fun d held => by simp [Hth, held]) i
  have cutA (i : ι) : (A.test i).workingAnchor - RQ.backstep < (points i).re :=
    (sub_lt_self _ RQ.backstep_positive).trans_le (anchorP i)
  have floorLe (i : ι) : floor ≤ (points i).re := clocked i _ (cutA i) (readyClock i)
  have startA (i : ι) : (A.test i).geometry.commonStart < (points i).re := by
    rw [(A.test i).geometry_backstep]
    exact cutA i
  have parts (i : ι) : Real.log (A.commonBound / least) < (points i).re ∧ Real.log D < (points i).re ∧
      U₀ < (points i).re := by
    have h : max (Real.log (A.commonBound / least)) (max (Real.log D) U₀) + 1 ≤ (points i).re := floorLe i
    have m3 := le_max_left (Real.log (A.commonBound / least)) (max (Real.log D) U₀)
    have m4 := le_max_right (Real.log (A.commonBound / least)) (max (Real.log D) U₀)
    have m5 := le_max_left (Real.log D) U₀
    have m6 := le_max_right (Real.log D) U₀
    exact ⟨by linarith, by linarith, by linarith⟩
  have bigHeight (i : ι) := (parts i).1
  have bigD (i : ι) := (parts i).2.1
  have bigU (i : ι) := (parts i).2.2
  have anchorPath (i : ι) : (A.test i).path.anchor ≤ (points i).re :=
    (A.test i).working_anchor_after_tuning.trans (anchorP i)
  have height (i : ι) : |(points i).im| ≤ least := by
    obtain ⟨sign, band, here⟩ := incident i
    have h := A.angular_height_bound i sign band here
    change |(points i).im| ≤ A.commonBound / Real.exp (points i).re at h
    refine h.trans ?_
    rw [div_le_iff₀ (Real.exp_pos _)]
    have e1 := Real.exp_lt_exp.mpr (bigHeight i)
    rw [Real.exp_log (div_pos A.commonBound_positive leastPos), div_lt_iff₀ leastPos] at e1
    linarith
  let point (i : ι) : κ := ⟨(i, points i), nonreal i, height i, incident i, ordinaryP i, anchorP i, jetsP i⟩
  -- the served points: the column of the point, a lower end a step before one backstep earlier
  have startO (i : ι) : O.start (point i) = (points i).re - back - (W.backstep + step + gap) :=
    start (point i)
  let lower (i : ι) : ℝ := (points i).re - (W.backstep + step)
  have cutLower (i : ι) : (A.test i).workingAnchor - RQ.backstep < lower i := by
    change (A.test i).workingAnchor - RQ.backstep < (points i).re - (W.backstep + step)
    linarith [anchorP i]
  have stripLower (i : ι) : O.start (point i) ≤ lower i := by
    rw [startO i]
    linarith
  -- the history of the points, one gap before their lower ends
  have earlyCut (i : ι) : (A.test i).workingAnchor - RQ.backstep < lower i - gap := by
    change (A.test i).workingAnchor - RQ.backstep < (points i).re - (W.backstep + step) - gap
    linarith [anchorP i]
  have earlyStrip (i : ι) : O.start (point i) ≤ lower i - gap := by
    rw [startO i]
    change (points i).re - back - (W.backstep + step + gap) ≤ (points i).re - (W.backstep + step) - gap
    linarith
  have earlyColumn (i : ι) : lower i - gap = (points i).re - (W.backstep + step + gap) := by
    change (points i).re - (W.backstep + step) - gap = _
    ring
  let rp (i : ι) : RealPoint V.chart A' O far gap := {
    member := point i
    time := (points i).re
    lower := lower i
    before := by change (points i).re - (W.backstep + step) < (points i).re; linarith
    cut := (cutLower i).le
    started := stripLower i
    ray := fun t past => by
      have late : (A.test i).workingAnchor - RQ.backstep < t := (cutLower i).trans past
      have h := ((V.chart.real_domain_product _).mp (carried.references i t late).1).2
      simp only [packetRealSourcePath, Fin.append_right] at h
      exact h
    ready := readyFar i
    early_cut := earlyCut i
    early_started := earlyStrip i
    early_ray := fun t past => by
      have late : (A.test i).workingAnchor - RQ.backstep < t := (earlyCut i).trans past
      have h := ((V.chart.real_domain_product _).mp (carried.references i t late).1).2
      simp only [packetRealSourcePath, Fin.append_right] at h
      exact h
    early_ready := by
      rw [earlyColumn i]
      exact slackHg i (points i).re (anchorP i) (readyHg i) }
  let ap (i : ι) : AnchoredPoint V.chart A' O far gap (W.backstep + step) :=
    ⟨rp i, anchorPath i, by
      change O.start (point i) ≤ (points i).re - (W.backstep + step)
      rw [startO i]
      linarith⟩
  have exactAt (i : ι) : (Bu.test (ap i)).geometry.commonStart = (points i).re - W.backstep := by
    refine exact (ap i) (cutLower i) (le_of_eq ?_) (slackHs₂ i (points i).re (anchorP i) (readyHs₂ i))
      (slackHs₁ i (points i).re (anchorP i) (readyHs₁ i))
    change (points i).re - (W.backstep + step) = (points i).re - W.backstep - step
    ring
  have admission : LiftAdmission V near (Bu.reindex ap) := by
    refine ⟨_, _, tracked.reindex ap, fun i => paths (ap i), fun i => ?_,
      rooms.elim (fun p h => ⟨p, h.1, fun i => h.2 (ap i)⟩),
      taylor.map (fun T => ⟨T.constant, T.constant_positive, T.smallJets, fun i => T.real_jet_bound (ap i),
        fun L i => T.positive_jet_small L (ap i), fun i => T.comparison (ap i)⟩),
      fun i => (facts (ap i)).2.2.2.2.2.2, fun i => seed (ap i), fun i => lifts (ap i)⟩
    exact rules (ap i) _ (explicit i)
      (((ap i).1.cut.trans (facts (ap i)).2.2.2.1).trans_eq (Bu.test (ap i)).geometry_backstep)
  refine ⟨Bu.reindex ap, admission, le_rfl, fun _ _ => le_rfl,
    fun _ => le_rfl, fun i => Bu.polylog_bound (ap i), fun i => Bu.buffer_bound (ap i), fun i => ?_⟩
  obtain ⟨whole, free, ordinary, lowerB, beforeB, joinsB, powerB⟩ := facts (ap i)
  change (Bu.test (ap i)).path.freeLog = (A.test i).path.freeLog at free
  change (Bu.test (ap i)).ordinary = O.test W.jetOrder (point i) at ordinary
  have value : (Bu.test (ap i)).ordinary.value (points i) = (A.test i).ordinary.value (points i) := by
    rw [ordinary, O.test_value]
    exact (hits (point i)).2
  have jetsB (e : ℕ) (low : e ≤ RQ.taylorOrder - 2) (j : Fin n) :
      realJet e (fun u => ((Bu.test (ap i)).ordinary.real_reference u j : ℂ)) (points i).re =
        realJet e (fun u => ((A.test i).ordinary.real_reference u j : ℂ)) (points i).re := by
    rw [ordinary, O.test_reference]
    exact stripJets (point i) e low j
  have backB := (Bu.test (ap i)).geometry_backstep
  have servedBefore : (Bu.test (ap i)).geometry.commonStart < (points i).re := by
    rw [exactAt i]
    linarith [W.backstep_positive]
  have cutB : (Bu.test (ap i)).workingAnchor - W.backstep < (points i).re := by
    rw [← backB]
    exact servedBefore
  have anchorB : (Bu.test (ap i)).workingAnchor ≤ (points i).re := by
    have h := exactAt i
    rw [backB] at h
    linarith
  -- the backgrounds, the logarithms and the rates at the column
  have background := referenceBackground_jets_eq V.chart (Bu.test (ap i)) (A.test i) free cutB (cutA i)
    (fun t past => (refs (ap i) t past).2) (fun t past => (carried.references i t past).2)
    (carried.references i _ (cutA i)).1 (r := 10) fun e low j => jetsB e (by omega) j
  have startPB : (Bu.test (ap i)).path.start < (points i).re :=
    (Bu.test (ap i)).path_backstep.trans_lt cutB
  have startPA : (A.test i).path.start < (points i).re := (A.test i).path_backstep.trans_lt (cutA i)
  have same (l : Fin m) := FreePath.log_rate_eq_at (Bu.test (ap i)).path (A.test i).path free startPB startPA
    (fun l => realJet_zero_eq (background 0 (by norm_num) l)) (fun l => realJet_one_eq (background 1 (by norm_num) l)) l
  have readyBu : Bu.threshold.Ready (Bu.test (ap i)).path (points i).re := fun d held => by
    rw [rateGap_eval_at (commonB d held) same]
    exact readyB i d held
  have source : packetRealSourcePath (Bu.test (ap i)) (points i).re = packetRealSourcePath (A.test i) (points i).re := by
    unfold packetRealSourcePath
    rw [free]
    congr 1
    funext j
    exact realJet_zero_eq (jetsB 0 (Nat.zero_le _) j)
  have wider : WiderGeometryAt (A.test i) (Bu.test (ap i)).geometry (points i).re c e 8 := by
    refine ⟨free, servedBefore, ?_, fun j => (same j).1, fun j => (same j).2, ?_, rays.buffer (ap i), ?_, ?_, ?_, ?_⟩
    · exact (Bu.geometry_error_bound (ap i) _ cutB.le).trans (errorSmall _ (bigU i).le)
    · exact (Bu.geometry_bound (ap i)).trans (le_max_right _ _)
    · exact ((rays.weight (ap i)).trans sideQ).trans (A.test i).side_weight_guard
    · rw [powerB]
      exact carried.side_power i
    · intro j
      rw [joinsB]
      refine ⟨?_, Finset.single_le_sum (fun l _ => (W.maximumJoinEpsilon_positive l).le) (Finset.mem_univ j)⟩
      have := (A.test i).join_epsilon_guard j
      linarith [joinsQ j]
    · intro sign j zero
      have served := rays.first (ap i) sign j zero (points i).re servedBefore
      have own := thinFar i sign j zero _ (anchorPath i) (anchorP i) (readyHt i)
      rw [(same j).2, source, free] at served
      have rate := (A.test i).geometry.rates_positive sign j (points i).re
        (by rw [(A.test i).geometry.common_start]; exact startA i)
      have deep := rays.positive (ap i) (points i).re servedBefore
      rw [source, free] at deep
      have least := lt_min (one_div_pos.mpr rate) deep
      have exp := Real.exp_lt_exp.mpr (bigD i)
      rw [Real.exp_log Dpos] at exp
      refine served.trans (le_trans ?_ own)
      rw [neg_le_neg_iff]
      exact div_le_div_of_nonneg_left least.le Dpos (by linarith)
  refine ⟨free, whole, ?_, value, jetsB, anchorB, readyBu, fun sign j here => ?_, fun d M held z => ?_, fun u => ?_⟩
  · change points i ∈ (Bu.test (ap i)).ordinary.domain
    rw [ordinary, O.test_domain]
    exact (hits (point i)).1
  · exact bands i (points i) (cutA i).le (startA i) (readyHb i) (Bu.test (ap i)) (Bu.backgroundControl (ap i))
      (fun sign j l _ held => Bu.background_domain (ap i) sign j l held) (Bu.background_value (ap i))
      (Bu.background_reference (ap i)) (fun sign j l => (Bu.background_bound (ap i) sign j l).trans (le_max_right _ _))
      cutB.le wider (fun e low l => (background e low l).symm) sign j here
  · change OrdinaryConstraint b M ((Bu.test (ap i)).ordinary.value z)
    rw [ordinary, O.test_value]
    exact affine (point i) d M held z
  · change (Bu.test (ap i)).ordinary.value u = complexify ((Bu.test (ap i)).ordinary.real_reference u)
    refine (Bu.test (ap i)).ordinary.real_agreement u ?_
    rw [ordinary, O.test_domain]
    change |(u : ℂ).im| < O.width
    rw [Complex.ofReal_im, abs_zero]
    exact O.width_positive

theorem exists_servedLiftWithAt (S : RoomService V near) {depth : RayDepth V.chart} (anchors : PacketRegimeWitness C₀)
    {growth : PacketRequest m n k b → ℝ} (P : ScalarAnswers V.carrier C growth) :
    ∃ jets₂ : ℕ, ∀ (a : P.Answer) {jets₁ : ℕ},
      ServesRoomsOwn V.chart V.mark V.order V.power near depth jets₁ (P.working a) →
      (P.working a).ordinary.larger ⊆ near → 10 ≤ (P.working a).taylorOrder →
      ∃ (side back : ℝ), (P.working a).backstep ≤ back ∧ ∀ {RQ : PacketRequest m n k b} {ι : Type}
        (A : ControlledPacketTests F b RQ ι),
        max jets₂ (2 * jets₁ + 2) ≤ RQ.jetOrder → max jets₂ (2 * jets₁ + 2) ≤ RQ.taylorOrder →
        side ≤ RQ.minimumSideWeight →
        (∀ j, 2 * RQ.maximumJoinEpsilon j ≤ (P.working a).maximumJoinEpsilon j) → back < RQ.backstep →
        12 ≤ RQ.taylorOrder → V.Carries A → (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - RQ.backstep)) →
        A.InAngularRooms → SlackThinRooms depth A → ∀ μ : VanishingModulus,
        ∃ (K : ComplexPathLiftControl) (H : RateThreshold m),
          (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
          ∀ points : ι → ℂ, (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
            (∀ i, H.Ready (A.test i).path (points i).re) →
            (∀ i j e, 0 < e → e ≤ RQ.taylorOrder →
              ‖realJet e (fun u => ((A.test i).ordinary.real_reference u j : ℂ)) (points i).re‖ ≤ μ.value (points i).re) →
            (∀ i, (points i).im ≠ 0) →
            (∀ i, ∃ sign band, points i ∈ ((A.test i).geometry.room sign band).domain) →
            (∀ i, complexify ((A.test i).ordinary.real_reference (points i).re) ∈ (P.working a).ordinary.smaller) →
            ∃ (B : ControlledPacketTests F b (P.working a) ι) (E : ∀ i, PacketEvaluation C (B.test i)),
              Nonempty (DifferentiatedPacketBounds B E) ∧ TrackedMembers V near growth B E ∧
              B.commonBound ≤ K.constant ∧ (∀ L u, (B.smallJets L).value u ≤ (K.smallJets L).value u) ∧
              (∀ u, B.geometry_error.value u ≤ K.geometryError.value u) ∧
              (∀ i, (B.test i).geometry.polylogPower ≤ K.polylogPower) ∧
              (∀ i, (B.test i).geometry.bufferPower ≤ K.bufferPower) ∧
              ∀ i, (B.test i).path.freeLog = (A.test i).path.freeLog ∧ (B.test i).path.domain = univ ∧
                points i ∈ (B.test i).ordinary.domain ∧
                (B.test i).ordinary.value (points i) = (A.test i).ordinary.value (points i) ∧
                (∀ e ≤ RQ.taylorOrder - 2, ∀ j,
                  realJet e (fun u => ((B.test i).ordinary.real_reference u j : ℂ)) (points i).re =
                    realJet e (fun u => ((A.test i).ordinary.real_reference u j : ℂ)) (points i).re) ∧
                (B.test i).workingAnchor ≤ (points i).re ∧ B.threshold.Ready (B.test i).path (points i).re ∧
                (∀ sign j, points i ∈ ((A.test i).geometry.room sign j).domain →
                  points i ∈ ((B.test i).geometry.room sign j).domain) ∧
                (∀ (d : ℕ) (M : Fin d → Fin n → ℝ), (∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) →
                  ∀ z, OrdinaryConstraint b M ((B.test i).ordinary.value z)) ∧
                ∀ u : ℝ, (B.test i).ordinary.value u = complexify ((B.test i).ordinary.real_reference u) := by
  obtain ⟨jets, ready⟩ := exists_servedAdmissionLift S (depth := depth) anchors
  refine ⟨jets, fun a {_} serves within order => ?_⟩
  obtain ⟨side, back, large, lift⟩ := ready (P.working a) serves within order
  refine ⟨side, back, large, fun {_ _} A jet taylor small angles later twelve carried paths angular thin μ => ?_⟩
  obtain ⟨K, H, names, samples⟩ := lift A jet taylor small angles later twelve carried paths angular thin μ
  refine ⟨K, H, names, fun points anchor far slow nonreal incident ordinary => ?_⟩
  obtain ⟨B, admitted, facts⟩ := samples points anchor far slow nonreal incident ordinary
  obtain ⟨E, bounds, tracked⟩ := admitted.read P a
  exact ⟨B, E, bounds, tracked, facts⟩

#print axioms LiftAdmission.read
#print axioms exists_servedAdmissionLift

/-- `exists_servedLiftWithAt` for a family slow on its whole forward range: its modulus bounds the jets at every point
after the working anchors. Source: `02-flags.tex:288–364,581–697`; `03-separation.tex:78–112,191–205,1211–1218`;
`04-calculus.tex:34–77,223–241,663–713,751–817`. -/
theorem exists_servedLiftWith (S : RoomService V near) {depth : RayDepth V.chart} (anchors : PacketRegimeWitness C₀)
    {growth : PacketRequest m n k b → ℝ} (P : ScalarAnswers V.carrier C growth) :
    ∃ jets₂ : ℕ, ∀ (a : P.Answer) {jets₁ : ℕ},
      ServesRoomsOwn V.chart V.mark V.order V.power near depth jets₁ (P.working a) →
      (P.working a).ordinary.larger ⊆ near → 10 ≤ (P.working a).taylorOrder →
      ∃ (side back : ℝ), (P.working a).backstep ≤ back ∧ ∀ {RQ : PacketRequest m n k b} {ι : Type}
        (A : ControlledPacketTests F b RQ ι),
        max jets₂ (2 * jets₁ + 2) ≤ RQ.jetOrder → max jets₂ (2 * jets₁ + 2) ≤ RQ.taylorOrder →
        side ≤ RQ.minimumSideWeight →
        (∀ j, 2 * RQ.maximumJoinEpsilon j ≤ (P.working a).maximumJoinEpsilon j) → back < RQ.backstep →
        12 ≤ RQ.taylorOrder → V.Carries A → (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - RQ.backstep)) →
        A.InAngularRooms → SlackThinRooms depth A → SlowForward A →
        ∃ (K : ComplexPathLiftControl) (H : RateThreshold m),
          (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
          ∀ points : ι → ℂ, (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
            (∀ i, H.Ready (A.test i).path (points i).re) → (∀ i, (points i).im ≠ 0) →
            (∀ i, ∃ sign band, points i ∈ ((A.test i).geometry.room sign band).domain) →
            (∀ i, complexify ((A.test i).ordinary.real_reference (points i).re) ∈ (P.working a).ordinary.smaller) →
            ∃ (B : ControlledPacketTests F b (P.working a) ι) (E : ∀ i, PacketEvaluation C (B.test i)),
              Nonempty (DifferentiatedPacketBounds B E) ∧ TrackedMembers V near growth B E ∧
              B.commonBound ≤ K.constant ∧ (∀ L u, (B.smallJets L).value u ≤ (K.smallJets L).value u) ∧
              (∀ u, B.geometry_error.value u ≤ K.geometryError.value u) ∧
              (∀ i, (B.test i).geometry.polylogPower ≤ K.polylogPower) ∧
              (∀ i, (B.test i).geometry.bufferPower ≤ K.bufferPower) ∧
              ∀ i, (B.test i).path.freeLog = (A.test i).path.freeLog ∧ (B.test i).path.domain = univ ∧
                points i ∈ (B.test i).ordinary.domain ∧
                (B.test i).ordinary.value (points i) = (A.test i).ordinary.value (points i) ∧
                (∀ e ≤ RQ.taylorOrder - 2, ∀ j,
                  realJet e (fun u => ((B.test i).ordinary.real_reference u j : ℂ)) (points i).re =
                    realJet e (fun u => ((A.test i).ordinary.real_reference u j : ℂ)) (points i).re) ∧
                (B.test i).workingAnchor ≤ (points i).re ∧ B.threshold.Ready (B.test i).path (points i).re ∧
                (∀ sign j, points i ∈ ((A.test i).geometry.room sign j).domain →
                  points i ∈ ((B.test i).geometry.room sign j).domain) ∧
                (∀ (d : ℕ) (M : Fin d → Fin n → ℝ), (∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) →
                  ∀ z, OrdinaryConstraint b M ((B.test i).ordinary.value z)) ∧
                ∀ u : ℝ, (B.test i).ordinary.value u = complexify ((B.test i).ordinary.real_reference u) := by
  obtain ⟨jets₂, liftAt⟩ := exists_servedLiftWithAt S (depth := depth) anchors P
  refine ⟨jets₂, fun a {jets₁} serves within orderW => ?_⟩
  obtain ⟨side, back, backLe, rest⟩ := liftAt a serves within orderW
  refine ⟨side, back, backLe,
    fun {RQ} {ι} A jetQ taylorQ sideQ joinsQ backQ twelve carried explicit angular thin slowA => ?_⟩
  obtain ⟨μ, small⟩ := slowA
  obtain ⟨K, H, names, lifted⟩ := rest A jetQ taylorQ sideQ joinsQ backQ twelve carried explicit angular thin μ
  exact ⟨K, H, names, fun points anchorP readyP => lifted points anchorP readyP fun i j e positive high =>
    small i j e positive high (points i).re ((sub_le_self _ RQ.backstep_positive.le).trans (anchorP i))⟩

/-- A carried family explicit from its cuts, in the angular rooms with a left slack and thin first rooms, slow on its
forward range, is lifted at its far complex points by served and tracked tests of an answer, at some number of jets.
Source: `02-flags.tex:288–364,581–697`; `03-separation.tex:78–112,191–205,1211–1218`;
`04-calculus.tex:34–77,223–241,663–713,751–817`. -/
theorem exists_servedLift (S : RoomService V near) {depth : RayDepth V.chart}
    {ceiling : ℕ → Fin m → ℝ}
    (serve : ∀ W : PacketRequest m n k b, BelowCeilings ceiling W →
      ServesRoomsIn V.chart V.mark V.order V.power near depth W) (anchors : PacketRegimeWitness C₀)
    {growth : PacketRequest m n k b → ℝ} (P : ScalarAnswers V.carrier C growth) (a : P.Answer)
    (within : (P.working a).ordinary.larger ⊆ near) (below : BelowCeilings ceiling (P.working a))
    (orderW : 10 ≤ (P.working a).taylorOrder) :
    ∃ (jets : ℕ) (side back : ℝ), (P.working a).backstep ≤ back ∧ ∀ {RQ : PacketRequest m n k b} {ι : Type}
      (A : ControlledPacketTests F b RQ ι),
      jets ≤ RQ.jetOrder → jets ≤ RQ.taylorOrder → side ≤ RQ.minimumSideWeight →
      (∀ j, 2 * RQ.maximumJoinEpsilon j ≤ (P.working a).maximumJoinEpsilon j) → back < RQ.backstep →
      12 ≤ RQ.taylorOrder → V.Carries A → (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - RQ.backstep)) →
      A.InAngularRooms → SlackThinRooms depth A → SlowForward A →
      ∃ (K : ComplexPathLiftControl) (H : RateThreshold m),
        (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
        ∀ points : ι → ℂ, (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
          (∀ i, H.Ready (A.test i).path (points i).re) → (∀ i, (points i).im ≠ 0) →
          (∀ i, ∃ sign band, points i ∈ ((A.test i).geometry.room sign band).domain) →
          (∀ i, complexify ((A.test i).ordinary.real_reference (points i).re) ∈ (P.working a).ordinary.smaller) →
          ∃ (B : ControlledPacketTests F b (P.working a) ι) (E : ∀ i, PacketEvaluation C (B.test i)),
            Nonempty (DifferentiatedPacketBounds B E) ∧ TrackedMembers V near growth B E ∧
            B.commonBound ≤ K.constant ∧ (∀ L u, (B.smallJets L).value u ≤ (K.smallJets L).value u) ∧
            (∀ u, B.geometry_error.value u ≤ K.geometryError.value u) ∧
            (∀ i, (B.test i).geometry.polylogPower ≤ K.polylogPower) ∧
            (∀ i, (B.test i).geometry.bufferPower ≤ K.bufferPower) ∧
            ∀ i, (B.test i).path.freeLog = (A.test i).path.freeLog ∧ (B.test i).path.domain = univ ∧
              points i ∈ (B.test i).ordinary.domain ∧
              (B.test i).ordinary.value (points i) = (A.test i).ordinary.value (points i) ∧
              (∀ e ≤ RQ.taylorOrder - 2, ∀ j,
                realJet e (fun u => ((B.test i).ordinary.real_reference u j : ℂ)) (points i).re =
                  realJet e (fun u => ((A.test i).ordinary.real_reference u j : ℂ)) (points i).re) ∧
              (B.test i).workingAnchor ≤ (points i).re ∧ B.threshold.Ready (B.test i).path (points i).re ∧
              (∀ sign j, points i ∈ ((A.test i).geometry.room sign j).domain →
                points i ∈ ((B.test i).geometry.room sign j).domain) ∧
              (∀ (d : ℕ) (M : Fin d → Fin n → ℝ), (∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) →
                ∀ z, OrdinaryConstraint b M ((B.test i).ordinary.value z)) ∧
              ∀ u : ℝ, (B.test i).ordinary.value u = complexify ((B.test i).ordinary.real_reference u) := by
  obtain ⟨side₀, lead₀, jets₁, lead0, families⟩ := serve _ below
  obtain ⟨jets₂, lift⟩ := exists_servedLiftWith S (depth := depth) anchors P
  obtain ⟨side, back, back0, rest⟩ := lift a (jets₁ := jets₁) ⟨side₀, lead₀, lead0, families⟩ within orderW
  exact ⟨max jets₂ (2 * jets₁ + 2), side, back, back0, rest⟩

#print axioms exists_servedLiftWithAt
#print axioms exists_servedLiftWith
#print axioms exists_servedLift

end Hilbert16.CleanRoom.JointGrowth
