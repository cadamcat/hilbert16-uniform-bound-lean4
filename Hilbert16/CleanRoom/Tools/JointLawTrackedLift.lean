import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.EarlierAnchor
import Hilbert16.CleanRoom.Calculus.EarlierFamilyTests
import Hilbert16.CleanRoom.Calculus.ExactAnchors
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.FixedLag
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LeftSlackOneFamily
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.RateGapLevels
import Hilbert16.CleanRoom.Calculus.RecedingLagAll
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
import Hilbert16.CleanRoom.Tools.JointLawCarriedLater
import Hilbert16.CleanRoom.Tools.JointLawColumnAgreement
import Hilbert16.CleanRoom.Tools.JointLawDepthPositive
import Hilbert16.CleanRoom.Tools.JointLawLiftThinnerFamily
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawServedLift
import Hilbert16.CleanRoom.Tools.JointLawServedLiftAnchored
import Hilbert16.CleanRoom.Tools.JointLawSidePointApart
import Hilbert16.CleanRoom.Tools.JointLawTrackedLiftPoints
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.RequestRooms.AngularRooms
/-! # Tracked lifts through the points of a carried family

The served lift through two points of one vertical line, as the tracked lift reads it, gives for every carried family
of a request below the working request of an answer, in the angular rooms with buffer powers at most eight, slow on its
forward range, explicit from its working starts and with the consecutive floor after its common starts, a tracked family
through any sequence of points of one band, at height between zero and the side of the band of their members, a fixed
distance past the cuts and far out at every rate and gap level. The family is read about anchors a fixed width after its
cuts, with its own ordinary tests (`testsAtEarlier`), at a backstep beyond the bound of the lift; its first rooms are cut thin where the depth of the chart is positive and its rooms are thinned to the buffer power nine; the
points keep their rooms. One fixed lag, the same for the thresholds of the lift and all rate and gap levels, lies behind
the points; the real points are moved off the ray on their columns, and above the room of the band before, the
side point of that room is the second point, apart from the point at the power eleven far out. The lifted family is
tracked, within the controls, forward ready, and certified at the points.
Source: `02-flags.tex:288–407,581–697`; `03-separation.tex:78–112,115–117,1211–1299,1335–1392`;
`04-calculus.tex:34–77,663–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Metric Hilbert16.Blueprint
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart C} {near : Set (ComplexSpace n)}

/-- The served lift through two points of one vertical line as the tracked lift reads it: the outputs of
`exists_servedLiftTwo_anchored` with the threshold of the lifted tests inside the threshold before the points, their side
weights at most the side bound, the second points in their rooms, the forward readings of the lifted paths from one unit
before their cuts, and their logarithms at most twice their speeds where one more threshold before the points is ready.
The lifted tests work from two units after the lag before the column of their points, at least two more than the backstep.
Source: `02-flags.tex:288–364,581–697`; `03-separation.tex:78–112,191–205,1211–1218,1335–1392`;
`04-calculus.tex:34–77,223–241,663–713,751–817`. -/
def TwoPointLiftReads (V : ServedChart C) (near : Set (ComplexSpace n)) (depth : RayDepth V.chart)
    {growth : PacketRequest m n k b → ℝ} (P : ScalarAnswers V.carrier C growth) (a : P.Answer) : Prop :=
  ∀ (s : ℕ) {sep : ℝ}, 0 < sep →
    ∃ (jets : ℕ) (side back : ℝ), (P.working a).backstep ≤ back ∧
      ∀ {RQ : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b RQ ι),
      jets ≤ RQ.jetOrder → jets ≤ RQ.taylorOrder → side ≤ RQ.minimumSideWeight →
      (∀ j, 2 * RQ.maximumJoinEpsilon j ≤ (P.working a).maximumJoinEpsilon j) → back < RQ.backstep →
      s + 14 ≤ RQ.taylorOrder → V.Carries A → A.InAngularRooms → SlackThinRooms depth A → SlowForward A →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - RQ.backstep)) →
      ∃ (K : ComplexPathLiftControl) (H : RateThreshold m) (forward : RateThreshold m → RateThreshold m)
        (rates : RateThreshold m), CommonFar A H ∧ (∀ G, CommonFar A G → CommonFar A (forward G)) ∧
        CommonFar A rates ∧
        ∀ (ν : Type) (index : ν → ι) (points seconds : ν → ℂ) (lag : ν → ℝ), (∀ i, 0 ≤ lag i) →
          (∀ i, (P.working a).backstep + 2 ≤ lag i) →
          (∀ i, lag i ≤ ((points i).re - (A.test (index i)).path.anchor) / 2) →
          (∀ i, (A.test (index i)).workingAnchor ≤ (points i).re - lag i) → (∀ i, 2 ≤ (points i).re - lag i) →
          (∀ i, H.Ready (A.test (index i)).path (points i).re) →
          (∀ i, H.Ready (A.test (index i)).path ((points i).re - lag i)) →
          (∀ i, (points i).im ≠ 0) →
          (∀ i, ∃ sign band, points i ∈ ((A.test (index i)).geometry.room sign band).domain) →
          (∀ i, complexify ((A.test (index i)).ordinary.real_reference (points i).re) ∈ (P.working a).ordinary.smaller) →
          (∀ i, (seconds i).re = (points i).re) →
          (∀ i, ∃ sign band, seconds i ∈ ((A.test (index i)).geometry.room sign band).domain) →
          (∀ i, seconds i = points i ∨
            ((seconds i).im ≠ 0 ∧ sep * |(seconds i).im| ^ s ≤ |(points i).im ^ 2 - (seconds i).im ^ 2|)) →
          ∃ (B : ControlledPacketTests F b (P.working a) ν) (E : ∀ i, PacketEvaluation C (B.test i)),
            Nonempty (DifferentiatedPacketBounds B E) ∧ TrackedMembers V near growth B E ∧
            B.commonBound ≤ K.constant ∧ (∀ L u, (B.smallJets L).value u ≤ (K.smallJets L).value u) ∧
            (∀ u, B.geometry_error.value u ≤ K.geometryError.value u) ∧
            (∀ i, (B.test i).geometry.polylogPower ≤ K.polylogPower) ∧
            (∀ i, (B.test i).geometry.bufferPower ≤ K.bufferPower) ∧
            (∀ i, (B.test i).path.anchor = (B.test i).workingAnchor) ∧
            (∀ i, ExplicitPath (B.test i).path ((B.test i).workingAnchor - (P.working a).backstep)) ∧
            B.threshold.comparisons ⊆ H.comparisons ∧ (∀ i, (B.test i).geometry.sideWeight ≤ side) ∧
            (∃ (width : ℝ) (slope : VanishingModulus), 0 < width ∧ ∀ i (z : ℂ), |z.im| < width →
              z ∈ (B.test i).ordinary.domain ∧ ‖deriv (B.test i).ordinary.value z‖ ≤ slope.value (points i).re) ∧
            (∀ G : RateThreshold m, CommonFar A G → ∀ i u,
              (B.test i).workingAnchor - (P.working a).backstep - 1 ≤ u →
              (forward G).Ready (A.test (index i)).path u → G.Ready (B.test i).path u) ∧
            (∀ i u, (B.test i).geometry.commonStart < u → rates.Ready (A.test (index i)).path u →
              ∀ l, (B.test i).path.referenceLog l u ≤ 2 * (B.test i).path.rate l u) ∧
            ∀ i, (B.test i).path.freeLog = (A.test (index i)).path.freeLog ∧
              (B.test i).ordinary.value (points i) = (A.test (index i)).ordinary.value (points i) ∧
              (B.test i).ordinary.value (seconds i) = (A.test (index i)).ordinary.value (seconds i) ∧
              (∀ e < 11, ∀ j,
                realJet e (fun u => ((B.test i).ordinary.real_reference u j : ℂ)) (points i).re =
                  realJet e (fun u => ((A.test (index i)).ordinary.real_reference u j : ℂ)) (points i).re) ∧
              (B.test i).workingAnchor = (points i).re - lag i + 2 ∧
              (∀ sign j, points i ∈ ((A.test (index i)).geometry.room sign j).domain →
                points i ∈ ((B.test i).geometry.room sign j).domain) ∧
              (∀ sign j, seconds i ∈ ((A.test (index i)).geometry.room sign j).domain →
                seconds i ∈ ((B.test i).geometry.room sign j).domain) ∧
              ∀ u : ℝ, (B.test i).ordinary.value u = complexify ((B.test i).ordinary.real_reference u)

/-- The served lift through two points of one vertical line tuned at its working anchors reads as the tracked lift reads it.
Source: `02-flags.tex:288–364,581–697`; `03-separation.tex:78–112,191–205,1211–1218,1335–1392`;
`04-calculus.tex:34–77,223–241,663–713,751–817`. -/
theorem twoPointLiftReads_of_lift (S : RoomService V near) {depth : RayDepth V.chart} {ceiling : ℕ → Fin m → ℝ}
    (serve : ∀ W : PacketRequest m n k b, BelowCeilings ceiling W →
      ServesRoomsIn V.chart V.mark V.order V.power near depth W) (anchors : PacketRegimeWitness C₀)
    {growth : PacketRequest m n k b → ℝ} (P : ScalarAnswers V.carrier C growth) (a : P.Answer)
    (within : (P.working a).ordinary.larger ⊆ near) (below : BelowCeilings ceiling (P.working a))
    (orderW : 10 ≤ (P.working a).taylorOrder) : TwoPointLiftReads V near depth P a := by
  intro s sep sep0
  obtain ⟨jets, side, back, backLe, lift⟩ := exists_servedLiftTwo_anchored S serve anchors P a within below orderW s sep0
  refine ⟨jets, side, back, backLe, fun A jetQ taylorQ sideQ joinsQ backLt order carried angular thin slowA explicitA => ?_⟩
  obtain ⟨K, H, forward, rates, commonH, -, commonF, commonR, points⟩ :=
    lift A jetQ taylorQ sideQ joinsQ backLt order carried angular thin slowA explicitA
  refine ⟨K, H, forward, rates, commonH, commonF, commonR, fun ν index points' seconds lag lag0 lagBig lagHalf anchorP two
    readyP readyLag nonreal incident ordinaryP vertical incident₂ cases => ?_⟩
  obtain ⟨B, E, bounds, tracked, common, small, error, polylog, buffer, anchored, explicit, -, -, inside, sideB, strip,
    forwardB, ratesB, each⟩ := points ν index points' seconds lag lag0 lagBig lagHalf anchorP two readyP readyLag nonreal
      incident ordinaryP vertical incident₂ cases
  refine ⟨B, E, bounds, tracked, common, small, error, polylog, buffer, anchored, explicit, inside, sideB, strip, forwardB,
    ratesB, fun i => ?_⟩
  obtain ⟨free, -, -, value, -, value₂, jetsE, anchor, -, pointsIn, secondsIn, -, real⟩ := each i
  exact ⟨free, value, value₂, jetsE, anchor, pointsIn, secondsIn, real⟩

private theorem realJet_zero_same {f g : ℝ → ℝ} {u : ℝ}
    (h : realJet 0 (fun t => (f t : ℂ)) u = realJet 0 (fun t => (g t : ℂ)) u) : f u = g u := by
  rw [Hilbert16.ImplicitRoots.realJet_ofReal, Hilbert16.ImplicitRoots.realJet_ofReal] at h
  simpa using h

private theorem realJet_one_same {f g : ℝ → ℝ} {u : ℝ}
    (h : realJet 1 (fun t => (f t : ℂ)) u = realJet 1 (fun t => (g t : ℂ)) u) : deriv f u = deriv g u := by
  rw [Hilbert16.ImplicitRoots.realJet_ofReal, Hilbert16.ImplicitRoots.realJet_ofReal] at h
  simpa [iteratedDeriv_one] using h

private theorem signedHeight_atHeight' (sign : Bool) (u v : ℝ) : signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

private theorem atHeight_re' (sign : Bool) (u v : ℝ) : (atHeight sign u v).re = u := by
  simp [atHeight]

private theorem im_eq_zero_of_signedHeight {sign : Bool} {z : ℂ} (h : signedHeight sign z = 0) : z.im = 0 := by
  cases sign <;> simp_all [signedHeight, lateralSign]

/-- The side point of the band before lies in the room of that band at the height of its side, which is positive. -/
private theorem sidePoint_room {R : PacketRequest m n k b} (T : PacketTest F n b R) (sign : Bool) {j : Fin m}
    (hj : 0 < j.val) {z : ℂ} (late : T.geometry.commonStart < z.re) :
    sidePointBefore T sign j hj z ∈ (T.geometry.room sign ⟨j.val - 1, by omega⟩).domain ∧
      signedHeight sign (sidePointBefore T sign j hj z) = (T.geometry.room sign ⟨j.val - 1, by omega⟩).side z.re ∧
      0 < (T.geometry.room sign ⟨j.val - 1, by omega⟩).side z.re ∧ (sidePointBefore T sign j hj z).re = z.re := by
  set Rm := T.geometry.room sign ⟨j.val - 1, by omega⟩
  have started : Rm.start < z.re := by rw [T.geometry.common_start]; exact late
  obtain ⟨lowGood, goodSide, sideUpper⟩ := Rm.ordered z.re started
  obtain ⟨goodPos, collarSmall⟩ := Rm.collar_small z.re started
  have collarPos := Rm.collar_positive z.re started
  have widthPos := Rm.side_positive z.re started
  have height : signedHeight sign (sidePointBefore T sign j hj z) = Rm.side z.re := signedHeight_atHeight' _ _ _
  have re : (sidePointBefore T sign j hj z).re = z.re := atHeight_re' _ _ _
  refine ⟨⟨by rw [re]; exact started, by rw [height, re]; linarith, by rw [height, re]; linarith⟩, height,
    by linarith, re⟩

/-- A point of a room at height zero lies in the first band. -/
private theorem band_zero_of_real {R : PacketRequest m n k b} (T : PacketTest F n b R) {sign : Bool} {j : Fin m}
    {z : ℂ} (here : z ∈ (T.geometry.room sign j).domain) (real : signedHeight sign z = 0) : j.val = 0 := by
  by_contra nonzero
  have pos : 0 < j.val := Nat.pos_of_ne_zero nonzero
  obtain ⟨started, low, _⟩ := here
  have late : T.geometry.commonStart < z.re := by rw [← T.geometry.common_start sign j]; exact started
  have enter := T.geometry.entering_boundary sign j pos z.re late
  set Rp := T.geometry.room sign ⟨j.val - 1, by omega⟩
  have startedP : Rp.start < z.re := by rw [T.geometry.common_start]; exact late
  obtain ⟨goodPos, collarSmall⟩ := Rp.collar_small z.re startedP
  rw [enter, real] at low
  linarith

/-- A path which follows the explicit rules down to a cut follows them down to the same cut about an earlier anchor: the
column of the tunings stays where it was. Source: `02-flags.tex:286–336,793–805`. -/
theorem explicitRulesTo_earlier {P : FreePath F} {cut : ℝ} (h : ExplicitRulesTo P cut) {a : ℝ} (late : P.start < a) :
    ExplicitRulesTo (earlierPath P late) cut := by
  obtain ⟨A, q, B, tuning, rules, small, marks, rising, column⟩ := h
  have same : a - (B + (a - P.anchor)) = P.anchor - B := by ring
  refine ⟨columnSequence A q P late, q, B + (a - P.anchor), tuning, fun l => globalFreeNodeRule_earlier (rules l) late
    (columnSequence A q P late) q (fun r => columnSequence_scale A q P late _)
    (fun i d child => columnSequence_capOwner A q P late i d child), small, fun i dependent => ?_,
    fun l u started past => ?_, ?_⟩
  · change (P.uncappedAnchor i).map _ = none
    simp [marks i dependent]
  · change P.referenceLog (F.freeNode l) (a - (B + (a - P.anchor))) ≤ P.referenceLog (F.freeNode l) u
    change a - (B + (a - P.anchor)) ≤ u at past
    rw [same] at past ⊢
    exact rising l u started past
  · change a - (B + (a - P.anchor)) ≤ cut
    linarith

set_option maxHeartbeats 16000000 in
/-- A served lift through two points of one vertical line, as the tracked lift reads it, gives tracked families through
the points of every carried family of a request below the working request of the answer, in the angular rooms with buffer
powers at most eight, slow on its forward range, explicit from its working starts and with the consecutive floor after its
common starts, along every sequence of points of one band at height between zero and the side of their band, a fixed
distance past the cuts and far out at every rate and gap level: one width `Dfix` (the bound of the lift and the depth
distance, and the backstep of the working request of the answer), fixed before the request, and twice the wanted distance
`Lc` of the points past the lifted working anchors. No backstep of the request enters.
Source: `02-flags.tex:288–407,581–697`; `03-separation.tex:78–112,115–117,1211–1299,1335–1392`;
`04-calculus.tex:34–77,663–817`. -/
theorem exists_trackedLift (S : RoomService V near) {depth : RayDepth V.chart} {ceiling : ℕ → Fin m → ℝ}
    (serve : ∀ W : PacketRequest m n k b, BelowCeilings ceiling W →
      ServesRoomsIn V.chart V.mark V.order V.power near depth W) (anchors : PacketRegimeWitness C₀)
    {growth : PacketRequest m n k b → ℝ} (P : ScalarAnswers V.carrier C growth) (a : P.Answer)
    (within : (P.working a).ordinary.larger ⊆ near) (below : BelowCeilings ceiling (P.working a))
    (orderW : 10 ≤ (P.working a).taylorOrder) :
    ∃ (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (Dfix : ℝ), (∀ j, 0 < θ j) ∧
    ∀ W : PacketRequest m n k b, jets ≤ W.jetOrder → jets ≤ W.taylorOrder → side ≤ W.minimumSideWeight →
      (∀ j, W.maximumJoinEpsilon j ≤ θ j) → W.ordinary.larger ⊆ (P.working a).ordinary.smaller →
    ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (lift : ι → Bool → Fin m → Tag),
      A.InAngularRooms → SlowForward A → (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - W.backstep)) →
      (∀ i v, (A.test i).geometry.commonStart < v →
        (Hilbert16.CleanRoom.LeftSlack.consecutiveFloor m).Ready (A.test i).path v) →
      (∀ i, (A.test i).geometry.bufferPower ≤ 8) → V.carrier.Carries A →
      (∀ i, lift i = V.mark (A.test i).path.freeLog) →
      ∃ (K : ComplexPathLiftControl) (H : RateThreshold m),
      ∀ (Lc : ℝ) (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
        (∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).domain) → (∀ q, 0 ≤ signedHeight sign (z q)) →
        (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign j).side (z q).re) →
        (∀ᶠ q in atTop, (A.test (i q)).workingAnchor - W.backstep + (Dfix + 2 * max Lc 0) ≤ (z q).re) →
        (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
          ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
        ∃ (ψ : ℕ → ℕ) (B : ControlledPacketTests F b (P.working a) ℕ) (E : ∀ q, PacketEvaluation C (B.test q))
          (_ : DifferentiatedPacketBounds B E) (_ : UniformFamilyControls B), StrictMono ψ ∧
          TrackedFamily V near growth B E ∧ B.UniformClockFreeThresholds ∧
          (∀ e ∈ B.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor) ∧
          Tendsto (fun q => (B.test q).workingAnchor) atTop atTop ∧
          (∀ q (l : Fin m) (u : ℝ), (B.test q).geometry.commonStart < u →
            (B.test q).path.referenceLog l u ≤ 2 * (B.test q).path.rate l u) ∧
          WithinControls B K H side ∧
          (∃ (width : ℝ) (slope : ℕ → ℝ), 0 < width ∧ Tendsto slope atTop (nhds 0) ∧ ∀ q (z : ℂ), |z.im| < width →
            z ∈ (B.test q).ordinary.domain ∧ ‖deriv (B.test q).ordinary.value z‖ ≤ slope q) ∧
          (∀ q, (B.test q).path.anchor = (B.test q).workingAnchor) ∧
          (∀ q, (B.test q).workingAnchor + Lc ≤ (z (ψ q)).re) ∧
          ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (lift (i (ψ q))) (B.test q) (E q) sign j (z (ψ q)) := by
  classical
  have reads := twoPointLiftReads_of_lift S serve anchors P a within below orderW
  have shape : LeftSlack.BlockShape F := LeftSlack.blockShape_of_saturated anchors.flag_saturated
  obtain ⟨jetsL, sideL, back, -, lifted⟩ := reads 11 one_pos
  obtain ⟨jetsD, cD, cD0, depthPos⟩ := exists_depthPositive S serve anchors (P.working a) within below
  refine ⟨max (max jetsL jetsD) 25, sideL, fun j => (P.working a).maximumJoinEpsilon j / 2,
    max (back + 1) (cD + 1) + 2 * (2 * (P.working a).backstep + 5),
    fun j => half_pos ((P.working a).maximumJoinEpsilon_positive j),
    fun W jetW taylorW sideW epsW boxes ι A lift angular slowA explicitA floorA buffersA carried marks => ?_⟩
  have jetL : jetsL ≤ W.jetOrder := (le_max_left _ _).trans ((le_max_left _ _).trans jetW)
  have taylorL : jetsL ≤ W.taylorOrder := (le_max_left _ _).trans ((le_max_left _ _).trans taylorW)
  have jetD : jetsD ≤ W.jetOrder := (le_max_right _ _).trans ((le_max_left _ _).trans jetW)
  have taylorD : jetsD ≤ W.taylorOrder := (le_max_right _ _).trans ((le_max_left _ _).trans taylorW)
  have taylor25 : 25 ≤ W.taylorOrder := (le_max_right _ _).trans taylorW
  -- the family read about anchors a fixed width after its cuts, at a backstep beyond the bound of the lift
  have s₁Pos : 0 < max (back + 1) (cD + 1) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let A₁ := testsAtEarlier A carried.tunedRules s₁Pos
  have cut₁ (i : ι) : (A₁.test i).workingAnchor - (withBackstep W _ s₁Pos).backstep =
      (A.test i).workingAnchor - W.backstep := testAtEarlier_cut (A.test i) s₁Pos
  have anchor₁Eq (i : ι) :
      (A₁.test i).workingAnchor = (A.test i).workingAnchor - W.backstep + max (back + 1) (cD + 1) := rfl
  have carried₁ : V.carrier.Carries A₁ := {
    tuned := fun i => (explicitRulesTo_earlier (carried.tuned i) (earlierAnchor_late (A.test i) s₁Pos)).mono (cut₁ i).ge
    side_power := carried.side_power
    references := fun i t late => carried.references i t (by rw [← cut₁ i]; exact late)
    taylor := testsAtEarlier_taylor A carried.tunedRules s₁Pos carried.taylor }
  have slow₁ : SlowForward A₁ := by
    obtain ⟨μ, bound⟩ := slowA
    exact ⟨μ, fun i j a pos high u late => bound i j a pos high u (by rw [← cut₁ i]; exact late)⟩
  have angular₁ : AngularRoomsBesideWidths A₁ := by
    obtain ⟨p, large, rooms⟩ := angular
    exact ⟨p, large, fun i => let ⟨eps, weight, _, power, first⟩ := rooms i; ⟨eps, weight, power, first⟩⟩
  -- positive depth after the working anchors, read one distance before by the left slack of the family
  have explicit₁ (i : ι) : ExplicitPath (A₁.test i).path ((A₁.test i).workingAnchor - (withBackstep W _ s₁Pos).backstep) := by
    rw [cut₁ i]
    exact (explicitA i).earlier (earlierAnchor_late (A.test i) s₁Pos)
  obtain ⟨Θ, commonΘ, positiveΘ⟩ := depthPos A₁ jetD taylorD (V.carrier_carries.mp carried₁) explicit₁ boxes
  have shortD : cD < (withBackstep W _ s₁Pos).backstep := by
    change cD < max (back + 1) (cD + 1)
    exact lt_max_of_lt_right (lt_add_one cD)
  have floor₁ (i : ι) (v : ℝ) (late : (A₁.test i).geometry.commonStart < v) :
      (Hilbert16.CleanRoom.LeftSlack.consecutiveFloor m).Ready (A₁.test i).path v :=
    (testAtEarlier_ready_iff (A.test i) s₁Pos (fun e he => (LeftSlack.consecutiveFloor_rateGap e he).clockFree) v).2
      (floorA i v late)
  obtain ⟨HΘ, commonHΘ, slackΘ⟩ := Hilbert16.CleanRoom.LeftSlack.far_ready_before shortD
    (Hilbert16.CleanRoom.LeftSlack.back_consecutive shape cD0 shortD floor₁) Θ commonΘ
  have positive₁ (i : ι) (u : ℝ) (working : (A₁.test i).workingAnchor ≤ u) (readyU : HΘ.Ready (A₁.test i).path u) :
      0 < depth.value (A₁.test i).path.freeLog u (packetRealSourcePath (A₁.test i) u) := by
    have tuned := (A₁.test i).working_anchor_after_tuning
    have back₁ := (A₁.test i).geometry_backstep
    exact positiveΘ i u (by linarith) (by linarith) (slackΘ i u working readyU)
  -- the cut family
  obtain ⟨A₂, same₂, -, -, keeps₂, -, -, carried₂, angular₂, thin₂, slowImp₂⟩ :=
    exists_liftThinnerFamily depth shape A₁ angular₁ carried₁ floor₁ commonHΘ positive₁
  have explicit₂ (i : ι) : ExplicitPath (A₂.test i).path ((A₂.test i).workingAnchor - (withBackstep W _ s₁Pos).backstep) := by
    rw [(same₂ i).1, (same₂ i).2.2.1]
    exact explicit₁ i
  have backLt : back < (withBackstep W _ s₁Pos).backstep :=
    (lt_add_one back).trans_le (le_max_left _ _)
  have joins (j : Fin m) : 2 * (withBackstep W _ s₁Pos).maximumJoinEpsilon j ≤ (P.working a).maximumJoinEpsilon j := by
    have := epsW j
    change W.maximumJoinEpsilon j ≤ (P.working a).maximumJoinEpsilon j / 2 at this
    change 2 * W.maximumJoinEpsilon j ≤ _
    linarith
  obtain ⟨K, H, forward, rates, commonH, commonForward, commonRates, lift₂⟩ :=
    lifted A₂ jetL taylorL sideW joins backLt (by change 11 + 14 ≤ W.taylorOrder; omega)
      (V.carrier_carries.mp carried₂) angular₂ thin₂ (slowImp₂ slow₁) explicit₂
  refine ⟨K, H, fun Lc sign j i z inRoom height sideLe dist far => ?_⟩
  -- the members of the three families
  have path₂ (q : ℕ) : (A₂.test (i q)).path = (A₁.test (i q)).path := (same₂ (i q)).1
  have ordinary₂ (q : ℕ) : (A₂.test (i q)).ordinary = (A.test (i q)).ordinary := (same₂ (i q)).2.1
  have anchor₂ (q : ℕ) : (A₂.test (i q)).workingAnchor = (A₁.test (i q)).workingAnchor := (same₂ (i q)).2.2.1
  have keepsA (q : ℕ) (sign' : Bool) (l : Fin m) (w : ℂ) (here : w ∈ ((A.test (i q)).geometry.room sign' l).domain)
      (low : 0 ≤ signedHeight sign' w)
      (high : signedHeight sign' w ≤ ((A.test (i q)).geometry.room sign' l).side w.re) :
      w ∈ ((A₂.test (i q)).geometry.room sign' l).domain :=
    keeps₂ (i q) sign' l w here low high
  have startA (q : ℕ) : (A.test (i q)).geometry.commonStart < (z q).re := by
    rw [← (A.test (i q)).geometry.common_start sign j]
    exact (inRoom q).1
  have cutA (q : ℕ) : (A.test (i q)).workingAnchor - W.backstep < (z q).re := by
    rw [← (A.test (i q)).geometry_backstep]
    exact startA q
  -- the lag, diagonally over the lift's threshold, its rate threshold and all rate and gap levels
  let Hs : ℕ → RateThreshold m := fun M => match M with
    | 0 => H
    | 1 => rates
    | L + 2 => rateGapLevel m L
  have commonHs (M : ℕ) : CommonFar A₁ (Hs M) := by
    match M with
    | 0 => exact commonH
    | 1 => exact commonRates
    | L + 2 => exact rateGapLevel_rateGap L
  -- the far thresholds are clock-free, so they are read alike on the paths about the earlier anchors
  have far₁ (H' : RateThreshold m) (shape' : ∀ e ∈ H'.comparisons, RateGapExpression e.1) :
      ∀ᶠ q in atTop, H'.Ready (A₁.test (i q)).path (z q).re :=
    (far H' shape').mono fun q h =>
      (testAtEarlier_ready_iff (A.test (i q)) s₁Pos (fun e he => (shape' e he).clockFree) _).2 h
  -- one fixed lag, the same for all thresholds, with the lifted points `Lc` past the lifted working anchors
  obtain ⟨lag₀, lagL, lagU, lag0₀, backLag⟩ := Hilbert16.CleanRoom.exists_fixedLag_forward anchors.flag_saturated A₁
    floor₁ (max Lc 0 + 2 * (P.working a).backstep + 4)
  obtain ⟨lag, lagDef⟩ : ∃ lag : ℕ → ℝ, ∀ q, lag q = lag₀ := ⟨fun _ => lag₀, fun _ => rfl⟩
  have lag0 (q : ℕ) : 0 ≤ lag q := by rw [lagDef]; exact lag0₀
  have lagMax : max (max Lc 0 + 2 * (P.working a).backstep + 4) 0 = max Lc 0 + 2 * (P.working a).backstep + 4 :=
    max_eq_left (by linarith [le_max_right Lc 0, (P.working a).backstep_positive])
  rw [lagMax] at lagU
  have movedLe : ∀ᶠ q in atTop, (A₁.test (i q)).workingAnchor + lag q ≤ (z q).re := by
    filter_upwards [dist] with q h
    rw [lagDef]
    linarith [anchor₁Eq (i q), le_max_right Lc 0, (P.working a).backstep_positive]
  have lagGood : ∀ᶠ q in atTop, lag q ≤ ((z q).re - (A₁.test (i q)).path.anchor) / 2 ∧
      (A₁.test (i q)).workingAnchor ≤ (z q).re - lag q := by
    filter_upwards [dist, movedLe] with q h hm
    refine ⟨?_, by linarith⟩
    rw [lagDef]
    have := (A₁.test (i q)).working_anchor_after_tuning
    linarith [anchor₁Eq (i q), le_max_right Lc 0, (P.working a).backstep_positive]
  have lagReady (M : ℕ) : ∀ᶠ q in atTop, ∀ t, (z q).re - lag q ≤ t → (Hs M).Ready (A₁.test (i q)).path t := by
    filter_upwards [Hilbert16.CleanRoom.fixedLag_eventually backLag i z far₁ (commonHs M), movedLe] with q h hm
    rw [lagDef] at hm ⊢
    exact h hm
  -- the points off the real ray and the second points
  have inRoom₂ (q : ℕ) : z q ∈ ((A₂.test (i q)).geometry.room sign j).domain :=
    keepsA q sign j (z q) (inRoom q) (height q) (sideLe q)
  choose p pRe pIm pRoom pSelf _pClose using fun q => ((A₂.test (i q)).geometry.room sign j).exists_offRay (inRoom₂ q) one_pos
  let second (q : ℕ) : ℂ := if hj : 0 < j.val then
      (if ((A.test (i q)).geometry.room sign ⟨j.val - 1, by omega⟩).upper (z q).re ≤ signedHeight sign (z q) then
        sidePointBefore (A.test (i q)) sign j hj (z q) else p q) else p q
  have secondRe (q : ℕ) : (second q).re = (p q).re := by
    simp only [second]
    split_ifs with hj above
    · rw [(sidePoint_room (A.test (i q)) sign hj (startA q)).2.2.2, pRe]
    · rfl
    · rfl
  have secondRoom (q : ℕ) : ∃ sign' band, second q ∈ ((A₂.test (i q)).geometry.room sign' band).domain := by
    simp only [second]
    split_ifs with hj above
    · obtain ⟨here, heightS, sidePos, reS⟩ := sidePoint_room (A.test (i q)) sign hj (startA q)
      exact ⟨sign, ⟨j.val - 1, by omega⟩, keepsA q sign _ _ here (by rw [heightS]; exact sidePos.le)
        (by rw [heightS, reS])⟩
    · exact ⟨sign, j, pRoom q⟩
    · exact ⟨sign, j, pRoom q⟩
  -- the far conditions, from one index on
  set c : ℝ := max 1 A.commonBound with hc
  have farRe : Tendsto (fun q => (z q).re) atTop atTop := by
    -- far out at the smallest logarithm, which is the exponential past the path starts
    have hm : 0 < m := by
      have h := (A.test (i 0)).path.smallest_last
      omega
    let last : Fin m := ⟨m - 1, by omega⟩
    rw [Filter.tendsto_atTop]
    intro T
    filter_upwards [far ⟨[(RateExpression.logarithm last, Real.exp T)]⟩ (fun e held => by
      rw [List.mem_singleton.mp held]
      exact Or.inl ⟨_, rfl⟩)] with q ready
    have hc := ready _ (List.mem_singleton_self _)
    have hlast : (A.test (i q)).path.smallestNode = last := by
      apply Fin.ext
      show (A.test (i q)).path.smallestNode.val = m - 1
      have h := (A.test (i q)).path.smallest_last
      omega
    have hstart : (A.test (i q)).path.start < (z q).re :=
      lt_of_le_of_lt (A.test (i q)).geometry.path_start (startA q)
    have hlog := (A.test (i q)).path.smallest_log (z q).re hstart
    rw [hlast] at hlog
    change Real.exp T ≤ (A.test (i q)).path.referenceLog last (z q).re at hc
    rw [hlog] at hc
    exact Real.exp_le_exp.mp hc
  have farMid : Tendsto (fun q => (z q).re - lag q) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ((tendsto_atTop_add_const_right atTop (-A₁.anchorFloor) farRe).atTop_div_const
      (by norm_num : (0 : ℝ) < 2))
    filter_upwards [lagGood] with q held
    have half := held.1
    have := A₁.anchor_floor (i q)
    linarith
  have bigLog : ∀ᶠ q in atTop, ∀ hj : 0 < j.val,
      1 * c ^ (2 * 8 + 4) * 2 ^ 8 ≤ (A.test (i q)).path.referenceLog ⟨j.val - 1, by omega⟩ (z q).re := by
    by_cases hj : 0 < j.val
    · have one := far ⟨[(RateExpression.logarithm ⟨j.val - 1, by omega⟩, 1 * c ^ (2 * 8 + 4) * 2 ^ 8)]⟩
        (fun e held => by
          rw [List.mem_singleton.mp held]
          exact Or.inl ⟨_, rfl⟩)
      filter_upwards [one] with q ready _
      exact ready _ (List.mem_singleton_self _)
    · exact Eventually.of_forall fun q hj' => (hj hj').elim
  have errorSmall : ∀ᶠ q in atTop, K.geometryError.value (z q).re ≤ 1 / 10 :=
    farRe.eventually (K.geometryError.tends_zero.eventually (eventually_le_nhds (by norm_num)))
  have allFar : ∀ᶠ q in atTop, 2 * (P.working a).backstep + 4 ≤ lag q ∧
      (lag q ≤ ((z q).re - (A₁.test (i q)).path.anchor) / 2 ∧ (A₁.test (i q)).workingAnchor ≤ (z q).re - lag q) ∧
      (∀ t, (z q).re - lag q ≤ t → H.Ready (A₁.test (i q)).path t) ∧
      (∀ t, (z q).re - lag q ≤ t → rates.Ready (A₁.test (i q)).path t) ∧
      (P.working a).backstep + 3 ≤ (z q).re - lag q ∧
      (∀ hj : 0 < j.val,
        1 * c ^ (2 * 8 + 4) * 2 ^ 8 ≤ (A.test (i q)).path.referenceLog ⟨j.val - 1, by omega⟩ (z q).re) ∧
      K.geometryError.value (z q).re ≤ 1 / 10 :=
    (Eventually.of_forall fun q => (show 2 * (P.working a).backstep + 4 ≤ lag q by
      rw [lagDef]; linarith [le_max_right Lc 0])).and (lagGood.and ((lagReady 0).and ((lagReady 1).and
      ((farMid.eventually_ge_atTop _).and (bigLog.and errorSmall)))))
  obtain ⟨N, hN⟩ := eventually_atTop.mp allFar
  -- the lift at the points from the index on
  let lags (q : ℕ) : ℝ := lag (q + N) - ((P.working a).backstep + 1)
  have farN (q : ℕ) := hN (q + N) (Nat.le_add_left N q)
  have lagsPos (q : ℕ) : 0 ≤ lags q := by
    have := (farN q).1
    change 0 ≤ lag (q + N) - ((P.working a).backstep + 1)
    linarith [(P.working a).backstep_positive]
  have lagsLe (q : ℕ) : lags q ≤ lag (q + N) := by
    change lag (q + N) - ((P.working a).backstep + 1) ≤ lag (q + N)
    linarith [(P.working a).backstep_positive]
  have pointsReady (q : ℕ) (t : ℝ) (late : (z (q + N)).re - lag (q + N) ≤ t) :
      H.Ready (A₂.test (i (q + N))).path t := by
    rw [path₂]
    exact (farN q).2.2.1 t late
  obtain ⟨B, E, ⟨bounds⟩, tracked, commonK, smallJ, geomErr, polyK, bufK, anchoredB, explicitB, thrSub, sideB,
      ⟨width, slope, width0, slopeB⟩, readsB, ratesB, perPoint⟩ :=
    lift₂ ℕ (fun q => i (q + N)) (fun q => p (q + N)) (fun q => second (q + N)) lags lagsPos
      (fun q => by
        change (P.working a).backstep + 2 ≤ lag (q + N) - ((P.working a).backstep + 1)
        linarith [(farN q).1])
      (fun q => by
        change lags q ≤ ((p (q + N)).re - (A₂.test (i (q + N))).path.anchor) / 2
        rw [pRe, path₂]
        exact (lagsLe q).trans (farN q).2.1.1)
      (fun q => by
        rw [pRe, anchor₂]
        linarith [(farN q).2.1.2, lagsLe q])
      (fun q => by
        change 2 ≤ (p (q + N)).re - lags q
        rw [pRe]
        have := (farN q).2.2.2.2.1
        change 2 ≤ (z (q + N)).re - (lag (q + N) - ((P.working a).backstep + 1))
        linarith [(P.working a).backstep_positive])
      (fun q => pointsReady q _ (by rw [pRe]; linarith [lag0 (q + N)]))
      (fun q => pointsReady q _ (by rw [pRe]; linarith [lagsLe q]))
      (fun q => pIm (q + N))
      (fun q => ⟨sign, j, pRoom (q + N)⟩)
      (fun q => by
        rw [pRe, ordinary₂]
        exact boxes (real_reference_mem_larger (A.test (i (q + N))) (startA (q + N))))
      (fun q => secondRe (q + N))
      (fun q => secondRoom (q + N))
      (fun q => by
        simp only [second]
        split_ifs with hj above
        · right
          have apart := sidePointBefore_apart (A.test (i (q + N))) hj (startA (q + N)) above (buffersA (i (q + N)))
            (le_max_left 1 A.commonBound) ((A.geometry_bound (i (q + N))).trans (le_max_right 1 A.commonBound)) one_pos
            ((farN q).2.2.2.2.2.1 hj)
          obtain ⟨imS, sepS⟩ := apart
          refine ⟨imS, ?_⟩
          have zp : p (q + N) = z (q + N) := by
            by_cases real : (z (q + N)).im = 0
            · exfalso
              have heightZero : signedHeight sign (z (q + N)) = 0 := by simp [signedHeight, real]
              have zero := band_zero_of_real (A.test (i (q + N))) (inRoom (q + N)) heightZero
              omega
            · exact pSelf (q + N) real
          rw [zp]
          exact sepS
        · left; rfl
        · left; rfl)
  -- the lifted family, its controls and its readings
  obtain ⟨⟨O, box, rays⟩, -, -, angularB, taylorB, liftsB, powerB, labelsB⟩ := tracked
  have ⟨p₀, _, common₀⟩ := angularB
  have anchorB (q : ℕ) : (B.test q).workingAnchor = (z (q + N)).re - lags q + 2 := by
    rw [(perPoint q).2.2.2.2.1]
    change (p (q + N)).re - lags q + 2 = _
    rw [pRe]
  have startB (q : ℕ) : (B.test q).geometry.commonStart = (z (q + N)).re - lag (q + N) + 3 := by
    rw [(B.test q).geometry_backstep, anchorB q]
    change (z (q + N)).re - (lag (q + N) - ((P.working a).backstep + 1)) + 2 - (P.working a).backstep = _
    ring
  let controls : UniformFamilyControls B := {
    start := 0
    start_bound := fun q => (B.test q).geometry_backstep.le.trans ((le_max_right _ _).trans (le_max_left _ _))
    path_bound := fun q => (B.test q).path_backstep.trans (le_max_left _ _)
    polylogPower := K.polylogPower
    polylog_bound := polyK
    bufferPower := K.bufferPower
    buffer_bound := bufK
    sideWeight := sideL
    side_weight_bound := sideB
    epsilon := p₀.epsilon
    epsilon_positive := fun l => (common₀ 0).1 l ▸ (B.test 0).geometry.epsilon_positive l
    epsilon_fixed := fun q => (common₀ q).1 }
  have forwardB : B.UniformClockFreeThresholds := by
    intro G _ names step paid
    have commonG : CommonFar A₂ G := fun e held => by
      obtain ⟨t, inB, same⟩ := names e held
      rw [same]
      exact commonH t (thrSub inB)
    obtain ⟨L, levelL⟩ := Hilbert16.Blueprint.RateThreshold.exists_rateGapLevel (commonForward G commonG)
    obtain ⟨N', hN'⟩ := eventually_atTop.mp ((tendsto_add_atTop_nat N).eventually (lagReady (L + 2)))
    refine ⟨N', fun q late u past => ?_⟩
    have window : (B.test q).workingAnchor - (P.working a).backstep - 1 ≤ u := by linarith
    have back' : (z (q + N)).re - lag (q + N) ≤ u := by
      rw [anchorB q] at past
      change (z (q + N)).re - (lag (q + N) - ((P.working a).backstep + 1)) + 2 - step ≤ u at past
      linarith
    have readyA : (Hs (L + 2)).Ready (A₁.test (i (q + N))).path u := hN' q late u back'
    change (rateGapLevel m L).Ready (A₁.test (i (q + N))).path u at readyA
    have readyA₂ : (forward G).Ready (A₂.test (i (q + N))).path u := by
      rw [path₂]
      exact levelL _ _ readyA
    exact readsB G commonG q u window readyA₂
  have heldB : TrackedFamily V near growth B E :=
    ⟨⟨O, box, ⟨rays, explicitB⟩⟩, angularB, taylorB, liftsB, powerB, labelsB⟩
  refine ⟨fun q => q + N, B, E, bounds, controls,
    fun q q' lt => Nat.add_lt_add_right lt N, heldB, forwardB,
    fun e held => Or.inl (commonH e (thrSub held)).clockFree, ?_, fun q l u late => ?_,
    ⟨thrSub, commonK, smallJ, geomErr, fun q => ⟨polyK q, bufK q, sideB q⟩⟩,
    ⟨width, fun q => slope.value (p (q + N)).re, width0, ?_, fun q z' low => slopeB q z' low⟩, anchoredB, ?_,
    fun q => ?_⟩
  · -- the working anchors recede
    refine tendsto_atTop_mono (fun q => ?_) (farMid.comp (tendsto_add_atTop_nat N))
    change (z (q + N)).re - lag (q + N) ≤ (B.test q).workingAnchor
    rw [anchorB q]
    change (z (q + N)).re - lag (q + N) ≤ (z (q + N)).re - (lag (q + N) - ((P.working a).backstep + 1)) + 2
    linarith [(P.working a).backstep_positive]
  · -- logarithms at most twice the speeds
    refine ratesB q u late ?_ l
    rw [path₂]
    refine (farN q).2.2.2.1 u ?_
    rw [startB q] at late
    linarith
  · -- the slope of the strips
    have far' : Tendsto (fun q => (p (q + N)).re) atTop atTop := by
      simp only [pRe]
      exact farRe.comp (tendsto_add_atTop_nat N)
    exact slope.tends_zero.comp far'
  · -- the lifted working anchors lie the wanted distance behind the points
    intro q
    have h : (z (q + N)).re - (B.test q).workingAnchor = lag (q + N) - ((P.working a).backstep + 3) := by
      rw [anchorB q]
      change _ - (_ - (lag (q + N) - ((P.working a).backstep + 1)) + 2) = _
      ring
    change (B.test q).workingAnchor + Lc ≤ (z (q + N)).re
    rw [lagDef] at h
    linarith [le_max_left Lc 0, (P.working a).backstep_positive]
  · -- the clauses of a certified test at the point
    change CertifiedPointClauses (A.test (i (q + N))) (lift (i (q + N))) (B.test q) (E q) sign j (z (q + N))
    obtain ⟨free₀, pVal, sVal, jets, -, pIn, sIn, realVal⟩ := perPoint q
    have free : (B.test q).path.freeLog = (A.test (i (q + N))).path.freeLog := by
      rw [path₂] at free₀
      exact free₀
    have pastB : (B.test q).workingAnchor - (P.working a).backstep < (z (q + N)).re := by
      rw [← (B.test q).geometry_backstep, startB q]
      linarith [(farN q).1, (P.working a).backstep_positive]
    have refEq : (B.test q).ordinary.real_reference (z (q + N)).re =
        (A.test (i (q + N))).ordinary.real_reference (z (q + N)).re := by
      funext l
      have h := jets 0 (by norm_num) l
      rw [pRe, ordinary₂] at h
      exact realJet_zero_same h
    have valueZ : (B.test q).ordinary.value (z (q + N)) = (A.test (i (q + N))).ordinary.value (z (q + N)) := by
      by_cases real : (z (q + N)).im = 0
      · have zr : z (q + N) = ((z (q + N)).re : ℂ) := Complex.ext rfl (by simp [real])
        have domA : (((z (q + N)).re : ℝ) : ℂ) ∈ (A.test (i (q + N))).ordinary.domain := by
          rw [← zr]
          exact ((A.test (i (q + N))).room_ordinary_range (inRoom (q + N))).1
        calc (B.test q).ordinary.value (z (q + N)) = (B.test q).ordinary.value ((z (q + N)).re : ℂ) := by
              rw [← zr]
          _ = complexify ((B.test q).ordinary.real_reference (z (q + N)).re) := realVal _
          _ = complexify ((A.test (i (q + N))).ordinary.real_reference (z (q + N)).re) := by rw [refEq]
          _ = (A.test (i (q + N))).ordinary.value ((z (q + N)).re : ℂ) :=
              ((A.test (i (q + N))).ordinary.real_agreement _ domA).symm
          _ = (A.test (i (q + N))).ordinary.value (z (q + N)) := by rw [← zr]
      · rw [← pSelf (q + N) real, pVal, ordinary₂]
    have inputZ : (B.test q).input (z (q + N)) = (A.test (i (q + N))).input (z (q + N)) := by
      unfold PacketTest.input
      rw [valueZ, free]
    have liftsZ : (E q).lift = lift (i (q + N)) := by rw [liftsB q, free, marks]
    -- the logarithms and the rates at the column
    have background := referenceBackground_jets_eq V.chart (B.test q) (A.test (i (q + N))) free pastB (cutA (q + N))
      (fun t past => (rays.references q t past).2) (fun t past => (carried.references (i (q + N)) t past).2)
      (carried.references (i (q + N)) _ (cutA (q + N))).1 (r := 1)
      (fun e low l => by
        have h := jets e (by omega) l
        rw [pRe, ordinary₂] at h
        exact h)
    have startPB : (B.test q).path.start < (z (q + N)).re := (B.test q).path_backstep.trans_lt pastB
    have startPA : (A.test (i (q + N))).path.start < (z (q + N)).re :=
      (A.test (i (q + N))).path_backstep.trans_lt (cutA (q + N))
    have same (l : Fin m) := FreePath.log_rate_eq_at (B.test q).path (A.test (i (q + N))).path free startPB startPA
      (fun l => realJet_zero_same (background 0 (by norm_num) l)) (fun l => realJet_one_same (background 1 le_rfl l)) l
    -- the point in the room of the lifted test
    have roomZ : z (q + N) ∈ ((B.test q).geometry.room sign j).domain := by
      by_cases real : (z (q + N)).im = 0
      · have heightZero : signedHeight sign (z (q + N)) = 0 := by simp [signedHeight, real]
        have zero := band_zero_of_real (A.test (i (q + N))) (inRoom (q + N)) heightZero
        have zr : z (q + N) = ((z (q + N)).re : ℂ) := Complex.ext rfl (by simp [real])
        rw [zr]
        refine (B.test q).geometry.root_ray j zero sign _ ?_
        rw [(B.test q).geometry.common_start, startB q]
        linarith [(farN q).1, (P.working a).backstep_positive]
      · rw [← pSelf (q + N) real]
        exact pIn sign j (pRoom (q + N))
    have errorZ : (B.test q).geometry.error.value (z (q + N)).re ≤ 1 / 10 :=
      ((B.geometry_error_bound q _ pastB.le).trans (geomErr _)).trans (farN q).2.2.2.2.2.2
    refine ⟨inputZ, liftsZ, fun l => (same l).2, fun l => (same l).1, roomZ, errorZ, fun hj above => ?_⟩
    -- above the room of the band before: the side point is the second point
    have sec : second (q + N) = sidePointBefore (A.test (i (q + N))) sign j hj (z (q + N)) := by
      simp only [second, dif_pos hj, if_pos above]
    obtain ⟨here, heightS, sidePos, reS⟩ := sidePoint_room (A.test (i (q + N))) sign hj (startA (q + N))
    have here₂ := keepsA (q + N) sign _ _ here (by rw [heightS]; exact sidePos.le) (by rw [heightS, reS])
    have inB := sIn sign ⟨j.val - 1, by omega⟩ (by rw [sec]; exact here₂)
    rw [sec] at inB sVal
    refine ⟨?_, ?_⟩
    · have low := inB.2.1
      rw [heightS, reS] at low
      exact low
    · unfold PacketTest.input
      rw [sVal, ordinary₂, free]

#print axioms exists_trackedLift

end Hilbert16.CleanRoom.JointGrowth
