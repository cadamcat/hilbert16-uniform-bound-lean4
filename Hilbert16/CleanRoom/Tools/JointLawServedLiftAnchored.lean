import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AngularSampleHeights
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.FirstRatesBelow
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.RayAgreement
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.StripHardConstants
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
import Hilbert16.CleanRoom.Tools.JointLawClockFreeComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawColumnAgreement
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawEarlyTargetStrips
import Hilbert16.CleanRoom.Tools.JointLawLaterAnchoredFamily
import Hilbert16.CleanRoom.Tools.JointLawLaterRetunedGeometry
import Hilbert16.CleanRoom.Tools.JointLawLiftBands
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawRetunedFreePath
import Hilbert16.CleanRoom.Tools.JointLawRetunedFreeRules
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawRoomsAtColumns
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawServedLift
import Hilbert16.CleanRoom.Tools.JointLawServedLiftFamily
import Hilbert16.CleanRoom.Tools.JointLawTwoPointStrips
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.RequestRooms.AngularRooms
/-! # Served lifts through two points tuned at their working anchors

A carried family slow on its whole forward range is lifted at two far complex points of one vertical line by served and
tracked tests of an answer whose free paths are tuned at their working anchors: the lifted tests of the served lift, with
their tuning anchors moved to their working anchors, are tracked again, and the answer replies on them. The strips
through the points are slow after every start with one modulus fixed before the points, which serves every window about
the moved anchors, and their derivatives on one strip are at most one vanishing modulus at the columns of the points.
Source: `02-flags.tex:288–364,581–697,793–834`; `03-separation.tex:78–112,191–205,1092–1103,1211–1218`;
`04-calculus.tex:34–77,223–241,660–713,751–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

/-- A path explicit from a column stays explicit from that column with its tuning anchor moved later: the column shift
moves with the anchor. Source: `02-flags.tex:288–336,429–487`. -/
theorem ExplicitPath.retuneFree {P : FreePath F} {cut : ℝ} (h : ExplicitPath P cut) (a : ℝ) (after : P.start < a) :
    ExplicitPath (P.retuneFree a after) cut := by
  obtain ⟨S, q, B, tuning, rules, small, marks, start, column⟩ := h
  obtain ⟨S', selected⟩ := exists_retunedRules_shift rules a after
  refine ⟨S', q, B + a - P.anchor, tuning, fun l => (selected l).retuneFree, small, fun i free => ?_, ?_, ?_⟩
  · rw [P.retuneFree_uncapped_other a after free]
    exact marks i free
  · intro l u later forward
    change P.start < u at later
    change a - (B + a - P.anchor) ≤ u at forward
    change P.referenceLog (F.freeNode l) (a - (B + a - P.anchor)) ≤ P.referenceLog (F.freeNode l) u
    rw [show a - (B + a - P.anchor) = P.anchor - B by ring] at forward ⊢
    exact start l u later forward
  · change a - (B + a - P.anchor) ≤ cut
    linarith

#print axioms ExplicitPath.retuneFree

end Hilbert16.CleanRoom

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Metric Hilbert16.Blueprint
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart C} {near : Set (ComplexSpace n)}

private theorem rateGap_eval_at {e : RateExpression m} (shape : RateGapExpression e) {P Q : FreePath F} {u : ℝ}
    (same : ∀ l, Q.referenceLog l u = P.referenceLog l u ∧ Q.rate l u = P.rate l u) : e.eval Q u = e.eval P u := by
  rcases shape with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, _, rfl⟩ | ⟨i, j, _, rfl⟩ <;>
    simp only [RateExpression.eval, (same _).1, (same _).2]

private theorem realJet_zero_eq {f g : ℝ → ℝ} {u : ℝ}
    (h : realJet 0 (fun t => (f t : ℂ)) u = realJet 0 (fun t => (g t : ℂ)) u) : f u = g u := by
  rw [Hilbert16.ImplicitRoots.realJet_ofReal, Hilbert16.ImplicitRoots.realJet_ofReal] at h
  simpa using h

private theorem packetRealSourcePath_congr {R : PacketRequest m n k b} {T U : PacketTest F n b R}
    (free : U.path.freeLog = T.path.freeLog) (ordinary : U.ordinary = T.ordinary) (t : ℝ) :
    packetRealSourcePath U t = packetRealSourcePath T t := by
  unfold packetRealSourcePath
  rw [free, ordinary]

private theorem realJet_one_eq {f g : ℝ → ℝ} {u : ℝ}
    (h : realJet 1 (fun t => (f t : ℂ)) u = realJet 1 (fun t => (g t : ℂ)) u) : deriv f u = deriv g u := by
  rw [Hilbert16.ImplicitRoots.realJet_ofReal, Hilbert16.ImplicitRoots.realJet_ofReal] at h
  simpa [iteratedDeriv_one] using h

set_option maxHeartbeats 4000000 in
/-- A carried family in the angular rooms with a left slack and thin first rooms, slow on its whole forward range and explicit
from its working starts, whose backstep exceeds a bound fixed with the answer, is lifted at two far complex points of one
vertical line by served and tracked tests of an answer, with the controls and the threshold chosen before the points, the
lags and the separation of the second points, and before the members which carry the points; the threshold compares rates
and gaps of the family only. Each lifted test works from a given lag before the column of its point, at least two past the
origin, and its free path is tuned at its working anchor: the answer replies on the tests with their tuning anchors moved to
their working anchors. The lifted tests are explicit from their working starts and slow there at the small jets of the
controls; the threshold of the lifted tests compares rates and gaps only, and the derivatives of their ordinary tests on one
strip are at most one vanishing modulus at the columns of the points. The lifted tests are moved two units later on their
paths, so that their paths carry the backgrounds of the chart from one unit before their cuts: there the lifted paths are
ready at every threshold of rates and gaps where a threshold fixed with it before the points is ready on the members, and
their logarithms are at most twice their speeds after their starts where one more threshold is ready on the members. Their
threshold lies in the threshold before the points, their side weights are at most the side bound, and the second points
keep their rooms.
Source: `02-flags.tex:288–364,581–697`; `03-separation.tex:78–112,191–205,1211–1218,1335–1374`;
`04-calculus.tex:34–77,223–241,663–713,751–817`. -/
theorem exists_servedLiftTwo_anchored (S : RoomService V near) {depth : RayDepth V.chart}
    {ceiling : ℕ → Fin m → ℝ}
    (serve : ∀ W : PacketRequest m n k b, BelowCeilings ceiling W →
      ServesRoomsIn V.chart V.mark V.order V.power near depth W) (anchors : PacketRegimeWitness C₀)
    {growth : PacketRequest m n k b → ℝ} (P : ScalarAnswers V.carrier C growth) (a : P.Answer)
    (within : (P.working a).ordinary.larger ⊆ near) (below : BelowCeilings ceiling (P.working a))
    (orderW : 10 ≤ (P.working a).taylorOrder) (s : ℕ) {sep : ℝ} (sep0 : 0 < sep) :
    ∃ (jets : ℕ) (side back : ℝ), (P.working a).backstep ≤ back ∧
      ∀ {RQ : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b RQ ι),
      jets ≤ RQ.jetOrder → jets ≤ RQ.taylorOrder → side ≤ RQ.minimumSideWeight →
      (∀ j, 2 * RQ.maximumJoinEpsilon j ≤ (P.working a).maximumJoinEpsilon j) → back < RQ.backstep →
      s + 14 ≤ RQ.taylorOrder → V.Carries A → A.InAngularRooms → SlackThinRooms depth A → SlowForward A →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - RQ.backstep)) →
      ∃ (K : ComplexPathLiftControl) (H : RateThreshold m) (forward : RateThreshold m → RateThreshold m)
        (rates : RateThreshold m), CommonFar A H ∧
        (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
        (∀ G, CommonFar A G → CommonFar A (forward G)) ∧ CommonFar A rates ∧
        ∀ (ν : Type) (index : ν → ι) (points seconds : ν → ℂ) (lag : ν → ℝ), (∀ i, 0 ≤ lag i) →
          (∀ i, (P.working a).backstep + 2 ≤ lag i) →
          (∀ i, lag i ≤ ((points i).re - (A.test (index i)).path.anchor) / 2) →
          (∀ i, (A.test (index i)).workingAnchor ≤ (points i).re - lag i) → (∀ i, 2 ≤ (points i).re - lag i) →
          (∀ i, H.Ready (A.test (index i)).path (points i).re) → (∀ i, H.Ready (A.test (index i)).path ((points i).re - lag i)) →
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
            (∀ i j a', 0 < a' → a' ≤ (P.working a).taylorOrder → ∀ u : ℝ,
              (B.test i).workingAnchor - (P.working a).backstep ≤ u →
              ‖realJet a' (fun v => ((B.test i).ordinary.real_reference v j : ℂ)) u‖ ≤ (K.smallJets 0).value u) ∧
            (∀ e ∈ B.threshold.comparisons, RateGapExpression e.1) ∧
            B.threshold.comparisons ⊆ H.comparisons ∧ (∀ i, (B.test i).geometry.sideWeight ≤ side) ∧
            (∃ (width : ℝ) (slope : VanishingModulus), 0 < width ∧ ∀ i (z : ℂ), |z.im| < width →
              z ∈ (B.test i).ordinary.domain ∧ ‖deriv (B.test i).ordinary.value z‖ ≤ slope.value (points i).re) ∧
            (∀ G : RateThreshold m, CommonFar A G → ∀ i u,
              (B.test i).workingAnchor - (P.working a).backstep - 1 ≤ u →
              (forward G).Ready (A.test (index i)).path u → G.Ready (B.test i).path u) ∧
            (∀ i u, (B.test i).geometry.commonStart < u → rates.Ready (A.test (index i)).path u →
              ∀ l, (B.test i).path.referenceLog l u ≤ 2 * (B.test i).path.rate l u) ∧
            ∀ i, (B.test i).path.freeLog = (A.test (index i)).path.freeLog ∧ (B.test i).path.domain = univ ∧
              points i ∈ (B.test i).ordinary.domain ∧
              (B.test i).ordinary.value (points i) = (A.test (index i)).ordinary.value (points i) ∧
              seconds i ∈ (B.test i).ordinary.domain ∧
              (B.test i).ordinary.value (seconds i) = (A.test (index i)).ordinary.value (seconds i) ∧
              (∀ e < 11, ∀ j,
                realJet e (fun u => ((B.test i).ordinary.real_reference u j : ℂ)) (points i).re =
                  realJet e (fun u => ((A.test (index i)).ordinary.real_reference u j : ℂ)) (points i).re) ∧
              (B.test i).workingAnchor = (points i).re - lag i + 2 ∧ B.threshold.Ready (B.test i).path (points i).re ∧
              (∀ sign j, points i ∈ ((A.test (index i)).geometry.room sign j).domain →
                points i ∈ ((B.test i).geometry.room sign j).domain) ∧
              (∀ sign j, seconds i ∈ ((A.test (index i)).geometry.room sign j).domain →
                seconds i ∈ ((B.test i).geometry.room sign j).domain) ∧
              (∀ (d : ℕ) (M : Fin d → Fin n → ℝ), (∀ z, OrdinaryConstraint b M ((A.test (index i)).ordinary.value z)) →
                ∀ z, OrdinaryConstraint b M ((B.test i).ordinary.value z)) ∧
              ∀ u : ℝ, (B.test i).ordinary.value u = complexify ((B.test i).ordinary.real_reference u) := by
  classical
  obtain ⟨jets, side, lead, gap, lead0, gap0, served⟩ := exists_servedTracked S serve anchors P a within below
  obtain ⟨jetsR, firstR⟩ := exists_firstRates_below S anchors
  refine ⟨max jets jetsR, side, (P.working a).backstep + 2 * max lead gap, by have := le_max_left lead gap; linarith,
    fun {RQ} {ι} A jetQ' taylorQ' sideQ joinsQ backLead twelve carried angular thin slowA explicitA => ?_⟩
  have jetQ : jets ≤ RQ.jetOrder := (le_max_left _ _).trans jetQ'
  have taylorQ : jets ≤ RQ.taylorOrder := (le_max_left _ _).trans taylorQ'
  have jetR : jetsR ≤ RQ.jetOrder := (le_max_right _ _).trans jetQ'
  have taylorR : jetsR ≤ RQ.taylorOrder := (le_max_right _ _).trans taylorQ'
  have β0 := (P.working a).backstep_positive
  have backQ : (P.working a).backstep < RQ.backstep := by have := le_max_left lead gap; linarith
  obtain ⟨H⟩ := carried.taylor
  have order : 11 + s + 3 ≤ RQ.taylorOrder := by omega
  -- the step below the gap between the backsteps
  let step : ℝ := (RQ.backstep - (P.working a).backstep) / 2
  have stepPos : 0 < step := half_pos (sub_pos.mpr backQ)
  have leadStep : lead < step := by
    change lead < (RQ.backstep - (P.working a).backstep) / 2
    have := le_max_left lead gap
    linarith
  have gapStep : gap < step := by
    change gap < (RQ.backstep - (P.working a).backstep) / 2
    have := le_max_right lead gap
    linarith
  have twoStep : RQ.backstep = (P.working a).backstep + 2 * step := by
    change RQ.backstep = (P.working a).backstep + 2 * ((RQ.backstep - (P.working a).backstep) / 2)
    ring
  have stepLt : (P.working a).backstep + step < RQ.backstep := by
    change (P.working a).backstep + (RQ.backstep - (P.working a).backstep) / 2 < RQ.backstep
    linarith
  have shiftPos : 0 < (P.working a).backstep + step := add_pos (P.working a).backstep_positive stepPos
  -- strip tests through all admissible points
  obtain ⟨back, least, backPos, -, leastPos, make⟩ :=
    controlledFamily_twoPointStrips_after A H 11 s order (innerRoom (P.working a).ordinary) sep0
  let Adm (p : ι × ℂ × ℂ × ℝ) : Prop := p.2.1.im ≠ 0 ∧ |p.2.1.im| ≤ least ∧
    (∃ sign band, p.2.1 ∈ ((A.test p.1).geometry.room sign band).domain) ∧
    complexify ((A.test p.1).ordinary.real_reference p.2.1.re) ∈ (P.working a).ordinary.smaller ∧
    (A.test p.1).workingAnchor ≤ p.2.1.re - p.2.2.2 ∧ p.2.2.1.re = p.2.1.re ∧ |p.2.2.1.im| ≤ least ∧
    (∃ sign band, p.2.2.1 ∈ ((A.test p.1).geometry.room sign band).domain) ∧
    (p.2.2.1 = p.2.1 ∨ (p.2.2.1.im ≠ 0 ∧ sep * |p.2.2.1.im| ^ s ≤ |p.2.1.im ^ 2 - p.2.2.1.im ^ 2|)) ∧
    0 ≤ p.2.2.2 ∧ p.2.2.2 ≤ (p.2.1.re - (A.test p.1).path.anchor) / 2
  let κ := {p : ι × ℂ × ℂ × ℝ // Adm p}
  obtain ⟨O, -, range, hits, hits₂, stripJets, start, affine, -, slowAfterO⟩ := make κ
    (fun q => 2 * (P.working a).backstep + step + gap + 2 + q.1.2.2.2)
    (fun q => add_nonneg (by linarith) q.2.2.2.2.2.2.2.2.2.2.1)
    (fun q => q.1.1) (fun q => q.1.2.1) (fun q => q.1.2.2.1) (fun q => q.2.2.2.1.choose)
    (fun q => q.2.2.2.2.2.2.2.2.1.choose) (fun q => q.2.2.2.1.choose_spec.choose)
    (fun q => q.2.2.2.2.2.2.2.2.1.choose_spec.choose) (fun q => q.2.1) (fun q => q.2.2.1)
    (fun q => q.2.2.2.1.choose_spec.choose_spec) (fun q => q.2.2.2.2.2.2.1) (fun q => q.2.2.2.2.2.2.2.1)
    (fun q => q.2.2.2.2.2.2.2.2.1.choose_spec.choose_spec) (fun q => q.2.2.2.2.2.2.2.2.2.1)
    (fun q => q.2.2.2.2.1)
  -- the strips are slow after every start, with one modulus fixed before the points
  obtain ⟨afterO, σ, slopeσ⟩ := slowAfterO slowA le_rfl ⟨A.angularHeightModulus, fun q =>
    ⟨A.angular_height_bound q.1.1 _ _ q.2.2.2.1.choose_spec.choose_spec, by
      have h := A.angular_height_bound q.1.1 _ _ q.2.2.2.2.2.2.2.2.1.choose_spec.choose_spec
      rwa [q.2.2.2.2.2.2.1] at h⟩⟩
  obtain ⟨μO, slowμ⟩ := (afterO O.start).upTo (max (P.working a).jetOrder (P.working a).taylorOrder)
  -- the service at the admissible points
  let A' := A.reindex (fun q : κ => q.1.1)
  obtain ⟨far, common, D, Bu, Eu, Dpos, ⟨boundsU⟩, tracked, commonB, rays, refs, pathsU, levelsU, facts, explicitU, Es,
    commonEs, exact⟩ :=
    served A' jetQ taylorQ (fun q => explicitA q.1.1) step leadStep O _
      (innerRoom (P.working a).ordinary).larger_compact_closure (innerRoom_box (P.working a).ordinary)
      (fun q _ hz => subset_closure (range q hz)) (afterO O.start)
  obtain ⟨Hs₁, commonHs₁, slackHs₁⟩ := thin.slack Es (fun d held => commonEs d held) (P.working a).backstep
    (P.working a).backstep_positive backQ
  obtain ⟨Hs₂, commonHs₂, slackHs₂⟩ := thin.slack Es (fun d held => commonEs d held) ((P.working a).backstep + step)
    shiftPos stepLt
  -- the served threshold a history before the lower ends of the points
  obtain ⟨Hg, commonHg, slackHg⟩ := thin.slack far (fun d held => common d held) ((P.working a).backstep + step + gap)
    (by linarith) (by linarith)
  -- the served threshold a history before the cuts of the lifted tests
  obtain ⟨Hg₂, commonHg₂, slackHg₂⟩ := thin.slack far (fun d held => common d held) ((P.working a).backstep + gap)
    (by linarith) (by linarith)
  -- the logarithms at most twice the speeds on the lifted paths
  obtain ⟨Hr, commonHr, ratesHr⟩ := firstR A' jetR taylorR (fun q => carried.tunedRules q.1.1) O _
    (innerRoom (P.working a).ordinary).larger_compact_closure ((innerRoom_box (P.working a).ordinary).trans within)
    (fun q _ hz => subset_closure (range q hz)) (afterO O.start)
  -- the forward readings of the served tests
  let forward : RateThreshold m → RateThreshold m := fun G =>
    if h : CommonFar A G then ⟨(levelsU G (fun d held => h d held)).choose.comparisons ++ far.comparisons⟩ else G
  have commonForward (G : RateThreshold m) (hG : CommonFar A G) : CommonFar A (forward G) := by
    intro d held
    have e : forward G = ⟨(levelsU G (fun d held => hG d held)).choose.comparisons ++ far.comparisons⟩ := dif_pos hG
    rw [e] at held
    rcases List.mem_append.mp held with h | h
    · exact (levelsU G (fun d held => hG d held)).choose_spec.1 d h
    · exact common d h
  -- the controls and the threshold, before the points
  let jetsK (L : ℝ) : VanishingModulus := {
    value := fun u => max ((Bu.smallJets L).value u) (μO.value u)
    nonnegative := fun u => le_max_of_le_right (μO.nonnegative u)
    tends_zero := by simpa using (Bu.smallJets L).tends_zero.max μO.tends_zero }
  let K : ComplexPathLiftControl := ⟨Bu.commonBound, Bu.commonBound_positive, jetsK, Bu.geometry_error,
    Bu.polylogBound, Bu.bufferBound⟩
  let c : ℝ := max A.commonBound Bu.commonBound
  have cPos : 0 < c := lt_max_of_lt_left A.commonBound_positive
  let e : ℝ := ∑ j, (P.working a).maximumJoinEpsilon j
  obtain ⟨Hb, commonHb, bands⟩ := controlledFamily_bandsAt A angular thin.buffers (by omega) orderW (e := e) cPos
    (le_max_left _ _)
  obtain ⟨Ht, commonHt, thinFar⟩ := thin.thin
  obtain ⟨U₀, errorSmall⟩ := eventually_atTop.mp
    (Bu.geometry_error.tends_zero.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 100 by norm_num)))
  let floor : ℝ := max (Real.log (A.commonBound / least)) (max (Real.log D) U₀) + 1
  obtain ⟨clock, commonClock, clocked⟩ := exists_commonFar_clock A floor
  let Hth : RateThreshold m := ⟨clock.comparisons ++ Bu.threshold.comparisons ++ Hb.comparisons ++
    Hs₁.comparisons ++ Hs₂.comparisons ++ far.comparisons ++ Ht.comparisons ++ Hg.comparisons ++ Hg₂.comparisons⟩
  have commonHth : CommonFar A Hth := fun d held => by
    simp only [Hth, List.mem_append] at held
    rcases held with (((((((held | held) | held) | held) | held) | held) | held) | held) | held
    · exact commonClock d held
    · exact commonB d held
    · exact commonHb d held
    · exact commonHs₁ d held
    · exact commonHs₂ d held
    · exact common d held
    · exact commonHt d held
    · exact commonHg d held
    · exact commonHg₂ d held
  refine ⟨K, Hth, forward, Hr, commonHth, fun d held => ?_, commonForward, fun d held => commonHr d held,
    fun ν index points seconds lag lag0 lagBig lagHalf anchorP two readyP readyLag nonreal incident ordinaryP vertical
    incident₂ cases => ?_⟩
  · simp only [Hth, List.mem_append] at held
    rcases held with (((((((held | held) | held) | held) | held) | held) | held) | held) | held
    · exact (commonClock d held).mem_threshold A
    · exact (commonB d held).mem_threshold A
    · exact (commonHb d held).mem_threshold A
    · exact (commonHs₁ d held).mem_threshold A
    · exact (commonHs₂ d held).mem_threshold A
    · exact (common d held).mem_threshold A
    · exact (commonHt d held).mem_threshold A
    · exact (commonHg d held).mem_threshold A
    · exact (commonHg₂ d held).mem_threshold A
  -- the readiness at the points and a lag before them
  have part {G : RateThreshold m} (inside : ∀ d ∈ G.comparisons, d ∈ Hth.comparisons) (i : ν) :
      G.Ready (A.test (index i)).path (points i).re := fun d held => readyP i d (inside d held)
  have partLag {G : RateThreshold m} (inside : ∀ d ∈ G.comparisons, d ∈ Hth.comparisons) (i : ν) :
      G.Ready (A.test (index i)).path ((points i).re - lag i) := fun d held => readyLag i d (inside d held)
  have anchorLag (i : ν) : (A.test (index i)).workingAnchor ≤ (points i).re - lag i := anchorP i
  have anchorAt (i : ν) : (A.test (index i)).workingAnchor ≤ (points i).re := (anchorLag i).trans (sub_le_self _ (lag0 i))
  have readyClock (i : ν) : clock.Ready (A.test (index i)).path (points i).re :=
    part (fun d held => by simp [Hth, held]) i
  have readyB (i : ν) : Bu.threshold.Ready (A.test (index i)).path (points i).re :=
    part (fun d held => by simp [Hth, held]) i
  have readyHb (i : ν) : Hb.Ready (A.test (index i)).path (points i).re :=
    part (fun d held => by simp [Hth, held]) i
  have readyHs₁ (i : ν) : Hs₁.Ready (A.test (index i)).path ((points i).re - lag i) :=
    partLag (fun d held => by simp [Hth, held]) i
  have readyHs₂ (i : ν) : Hs₂.Ready (A.test (index i)).path ((points i).re - lag i) :=
    partLag (fun d held => by simp [Hth, held]) i
  have readyFar (i : ν) : far.Ready (A.test (index i)).path ((points i).re - lag i) :=
    partLag (fun d held => by simp [Hth, held]) i
  have readyHt (i : ν) : Ht.Ready (A.test (index i)).path (points i).re :=
    part (fun d held => by simp [Hth, held]) i
  have readyHg (i : ν) : Hg.Ready (A.test (index i)).path ((points i).re - lag i) :=
    partLag (fun d held => by simp [Hth, held]) i
  have readyHg₂ (i : ν) : Hg₂.Ready (A.test (index i)).path ((points i).re - lag i) :=
    partLag (fun d held => by simp [Hth, held]) i
  have cutA (i : ν) : (A.test (index i)).workingAnchor - RQ.backstep < (points i).re :=
    (sub_lt_self _ RQ.backstep_positive).trans_le (anchorAt i)
  have floorLe (i : ν) : floor ≤ (points i).re := clocked (index i) _ (cutA i) (readyClock i)
  have startA (i : ν) : (A.test (index i)).geometry.commonStart < (points i).re := by
    rw [(A.test (index i)).geometry_backstep]
    exact cutA i
  have parts (i : ν) : Real.log (A.commonBound / least) < (points i).re ∧ Real.log D < (points i).re ∧
      U₀ < (points i).re := by
    have h : max (Real.log (A.commonBound / least)) (max (Real.log D) U₀) + 1 ≤ (points i).re := floorLe i
    have m3 := le_max_left (Real.log (A.commonBound / least)) (max (Real.log D) U₀)
    have m4 := le_max_right (Real.log (A.commonBound / least)) (max (Real.log D) U₀)
    have m5 := le_max_left (Real.log D) U₀
    have m6 := le_max_right (Real.log D) U₀
    exact ⟨by linarith, by linarith, by linarith⟩
  have bigHeight (i : ν) := (parts i).1
  have bigD (i : ν) := (parts i).2.1
  have bigU (i : ν) := (parts i).2.2
  have anchorPath (i : ν) : (A.test (index i)).path.anchor ≤ (points i).re - lag i :=
    (A.test (index i)).working_anchor_after_tuning.trans (anchorLag i)
  have anchorPoint (i : ν) : (A.test (index i)).path.anchor ≤ (points i).re := (anchorPath i).trans (sub_le_self _ (lag0 i))
  have height (i : ν) : |(points i).im| ≤ least := by
    obtain ⟨sign, band, here⟩ := incident i
    have h := A.angular_height_bound (index i) sign band here
    change |(points i).im| ≤ A.commonBound / Real.exp (points i).re at h
    refine h.trans ?_
    rw [div_le_iff₀ (Real.exp_pos _)]
    have e1 := Real.exp_lt_exp.mpr (bigHeight i)
    rw [Real.exp_log (div_pos A.commonBound_positive leastPos), div_lt_iff₀ leastPos] at e1
    linarith
  have height₂ (i : ν) : |(seconds i).im| ≤ least := by
    obtain ⟨sign, band, here⟩ := incident₂ i
    have h := A.angular_height_bound (index i) sign band here
    change |(seconds i).im| ≤ A.commonBound / Real.exp (seconds i).re at h
    rw [vertical i] at h
    refine h.trans ?_
    rw [div_le_iff₀ (Real.exp_pos _)]
    have e1 := Real.exp_lt_exp.mpr (bigHeight i)
    rw [Real.exp_log (div_pos A.commonBound_positive leastPos), div_lt_iff₀ leastPos] at e1
    linarith
  let point (i : ν) : κ := ⟨(index i, points i, seconds i, lag i), nonreal i, height i, incident i, ordinaryP i, anchorLag i,
    vertical i, height₂ i, incident₂ i, cases i, lag0 i, lagHalf i⟩
  -- the served points: a lag before the column of the point, a lower end a step before one backstep earlier
  have startO (i : ν) : O.start (point i) = (points i).re - back - (2 * (P.working a).backstep + step + gap + 2 + lag i) :=
    start (point i)
  let time (i : ν) : ℝ := (points i).re - lag i
  let lower (i : ν) : ℝ := time i - ((P.working a).backstep + step)
  have cutLower (i : ν) : (A.test (index i)).workingAnchor - RQ.backstep < lower i := by
    change (A.test (index i)).workingAnchor - RQ.backstep < (points i).re - lag i - ((P.working a).backstep + step)
    linarith [anchorLag i]
  have stripLower (i : ν) : O.start (point i) ≤ lower i := by
    rw [startO i]
    linarith
  -- the history of the points, one gap before their lower ends
  have earlyCut (i : ν) : (A.test (index i)).workingAnchor - RQ.backstep < lower i - gap := by
    change (A.test (index i)).workingAnchor - RQ.backstep < (points i).re - lag i - ((P.working a).backstep + step) - gap
    linarith [anchorLag i]
  have earlyStrip (i : ν) : O.start (point i) ≤ lower i - gap := by
    rw [startO i]
    change (points i).re - back - (2 * (P.working a).backstep + step + gap + 2 + lag i) ≤
      (points i).re - lag i - ((P.working a).backstep + step) - gap
    linarith
  have earlyColumn (i : ν) : lower i - gap = (points i).re - lag i - ((P.working a).backstep + step + gap) := by
    change (points i).re - lag i - ((P.working a).backstep + step) - gap = _
    ring
  let rp (i : ν) : RealPoint V.chart A' O far gap := {
    member := point i
    time := time i
    lower := lower i
    before := by change time i - ((P.working a).backstep + step) < time i; linarith
    cut := (cutLower i).le
    started := stripLower i
    ray := fun t past => by
      have late : (A.test (index i)).workingAnchor - RQ.backstep < t := (cutLower i).trans past
      have h := ((V.chart.real_domain_product _).mp (carried.references (index i) t late).1).2
      simp only [packetRealSourcePath, Fin.append_right] at h
      exact h
    ready := readyFar i
    early_cut := earlyCut i
    early_started := earlyStrip i
    early_ray := fun t past => by
      have late : (A.test (index i)).workingAnchor - RQ.backstep < t := (earlyCut i).trans past
      have h := ((V.chart.real_domain_product _).mp (carried.references (index i) t late).1).2
      simp only [packetRealSourcePath, Fin.append_right] at h
      exact h
    early_ready := by
      rw [earlyColumn i]
      exact slackHg (index i) ((points i).re - lag i) (anchorLag i) (readyHg i) }
  let ap (i : ν) : AnchoredPoint V.chart A' O far gap ((P.working a).backstep + step) :=
    ⟨rp i, anchorPath i, by
      change O.start (point i) ≤ (points i).re - lag i - ((P.working a).backstep + step)
      rw [startO i]
      linarith⟩
  have exactAt (i : ν) : (Bu.test (ap i)).geometry.commonStart = (points i).re - lag i - (P.working a).backstep := by
    refine exact (ap i) (cutLower i) (le_of_eq ?_) (slackHs₂ (index i) ((points i).re - lag i) (anchorLag i) (readyHs₂ i))
      (slackHs₁ (index i) ((points i).re - lag i) (anchorLag i) (readyHs₁ i))
    change (points i).re - lag i - ((P.working a).backstep + step) = (points i).re - lag i - (P.working a).backstep - step
    ring
  -- the lifted tests with their tuning anchors moved to their working anchors
  have anchorBu (i : ν) : (Bu.test (ap i)).workingAnchor = (points i).re - lag i := by
    have h := exactAt i
    rw [(Bu.test (ap i)).geometry_backstep] at h
    linarith
  have ordinaryBu (i : ν) : (Bu.test (ap i)).ordinary = O.test (P.working a).jetOrder (point i) := (facts (ap i)).2.2.1
  have startLe (i : ν) : O.start (point i) ≤ (Bu.test (ap i)).workingAnchor - (P.working a).backstep := by
    rw [startO i, anchorBu i]
    linarith [backPos, stepPos, lag0 i, gap0]
  let B₀ := Bu.reindex ap
  have tracked₀ := tracked.reindex ap
  -- the lifted tests moved two units later on their paths
  let flags₀ (i : ν) : PacketFlagEvaluation C (B₀.test i) := {
    lift := (Eu (ap i)).lift
    root_lifts := (Eu (ap i)).root_lifts
    background := (Eu (ap i)).background
    logarithm := (Eu (ap i)).logarithm
    background_lift := (Eu (ap i)).background_lift
    logarithm_lift := (Eu (ap i)).logarithm_lift
    background_identity := (Eu (ap i)).background_identity
    logarithm_identity := (Eu (ap i)).logarithm_identity
    cutoffDomain := (Eu (ap i)).cutoffDomain
    cutoff := (Eu (ap i)).cutoff }
  obtain ⟨Rr, seedR, angularR, taylorR', -, liftsR⟩ := contextTests_reanchor_at_order B₀ tracked₀.angular flags₀
    tracked₀.taylor (fun i => (B₀.test i).workingAnchor + 2) (fun i => by linarith)
  have pathR (i : ν) : (Rr.family.test i).path = (Bu.test (ap i)).path := (Rr.tests i).path
  have ordR (i : ν) : (Rr.family.test i).ordinary = (Bu.test (ap i)).ordinary := (Rr.tests i).ordinary
  have anchorR (i : ν) : (Rr.family.test i).workingAnchor = (points i).re - lag i + 2 :=
    (Rr.tests i).anchor.trans (by change (Bu.test (ap i)).workingAnchor + 2 = _; rw [anchorBu i])
  have inThreshold (e : RateExpression m × ℝ) (held : e ∈ Rr.family.threshold.comparisons) :
      e ∈ Bu.threshold.comparisons := by
    rw [Rr.threshold] at held
    exact held
  have far₀ (i : ν) : 2 ≤ (Rr.family.test i).workingAnchor := by
    rw [anchorR i]
    linarith [two i]
  have clock₀ : ∀ e ∈ Rr.family.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor :=
    fun e held => Or.inl (commonB e (inThreshold e held)).clockFree
  have slowJets (i : ν) (j : Fin n) (a' : ℕ) (pos : 0 < a') (high : a' ≤ max (P.working a).jetOrder (P.working a).taylorOrder)
      (u : ℝ) (cut : (Rr.family.test i).workingAnchor - (P.working a).backstep ≤ u) :
      ‖realJet a' (fun v => ((Rr.family.test i).ordinary.real_reference v j : ℂ)) u‖ ≤ μO.value u := by
    rw [ordR i, ordinaryBu i, O.test_reference]
    rw [anchorR i] at cut
    exact slowμ a' pos high (point i) j u ((startLe i).trans (by rw [anchorBu i]; linarith))
  have slow₀ : ∀ i j a', 0 < a' → a' ≤ (P.working a).jetOrder → ∀ u : ℝ,
      (Rr.family.test i).workingAnchor - (P.working a).backstep ≤ u →
        ‖realJet a' (fun v => ((Rr.family.test i).ordinary.real_reference v j : ℂ)) u‖ ≤ μO.value u :=
    fun i j a' pos high u cut => slowJets i j a' pos (high.trans (le_max_left _ _)) u cut
  let B' := Rr.family.retuneLater far₀ clock₀ μO slow₀
  let O' := O.reindex point
  have rays' : TrackedRays V near B' O' (closure (innerRoom (P.working a).ordinary).larger) := {
    whole := fun i => by
      change (Rr.family.test i).path.domain = univ
      rw [pathR i]
      exact (facts (ap i)).1
    references := fun i t past => by
      have late : (Bu.test (ap i)).workingAnchor - (P.working a).backstep < t := by
        have h : (Rr.family.test i).workingAnchor - (P.working a).backstep < t := past
        rw [anchorR i] at h
        rw [anchorBu i]
        linarith
      obtain ⟨inDomain, bg⟩ := refs (ap i) t late
      have src : packetRealSourcePath (Rr.family.test i) t = packetRealSourcePath (Bu.test (ap i)) t :=
        packetRealSourcePath_congr (by rw [pathR i]) (ordR i) t
      change packetRealSourcePath (Rr.family.test i) t ∈ _ ∧ (Rr.family.test i).path.referenceBackground t =
        V.chart.realBackgroundFunction (packetRealSourcePath (Rr.family.test i) t)
      rw [src, pathR i]
      exact ⟨inDomain, bg⟩
    compact := (innerRoom (P.working a).ordinary).larger_compact_closure
    inside := (innerRoom_box (P.working a).ordinary).trans within
    range := fun i z hz => subset_closure (range (point i) hz)
    slow := (afterO O.start).reindex point
    ordinary := fun i => by
      change (Rr.family.test i).ordinary = _
      rw [ordR i]
      exact ordinaryBu i
    started := fun i => by
      change O.start (point i) ≤ (Rr.family.test i).workingAnchor - (P.working a).backstep
      have h := startLe i
      rw [anchorBu i] at h
      rw [anchorR i]
      linarith }
  have explicitR (i : ν) : ∃ late, ExplicitPath (Rr.family.test i).path late := by
    have e := tracked₀.explicit i
    change ∃ late, ExplicitPath (Bu.test (ap i)).path late at e
    rw [← pathR i] at e
    exact e
  -- the lifted tests follow the explicit rules down to their cuts, two units later than those of the tracked tests
  have rulesR (i : ν) :
      ExplicitRulesTo (Rr.family.test i).path ((Rr.family.test i).workingAnchor - (P.working a).backstep) := by
    have e := tracked₀.rules i
    change ExplicitRulesTo (Bu.test (ap i)).path ((Bu.test (ap i)).workingAnchor - (P.working a).backstep) at e
    rw [anchorBu i] at e
    rw [pathR i, anchorR i]
    exact e.mono (by linarith)
  have rules' (i : ν) : ExplicitRulesTo (B'.test i).path ((B'.test i).workingAnchor - (P.working a).backstep) :=
    (rulesR i).retuneFree _ _
  have angular' : B'.InAngularRooms := by
    obtain ⟨p, sideP, inRooms⟩ := angularR
    exact ⟨p, sideP, fun i => inRooms i⟩
  have taylor' : Nonempty (OrdinaryTaylorControl B' (P.working a).taylorOrder) := by
    obtain ⟨T₀⟩ := taylorR'
    exact ⟨{ constant := T₀.constant
             constant_positive := T₀.constant_positive
             smallJets := fun _ => μO
             real_jet_bound := T₀.real_jet_bound
             positive_jet_small := fun _ i j a' pos high u _ cut _ =>
               slowJets i j a' pos (high.trans (le_max_right _ _)) u cut
             comparison := T₀.comparison }⟩
  have high' (i : ν) : (B'.test i).geometry.sidePower ≤ V.power := by
    change (Rr.family.test i).geometry.sidePower ≤ V.power
    rw [(Rr.tests i).sidePower]
    exact (facts (ap i)).2.2.2.2.2.2.le
  let seed' (i : ν) : PacketFlagEvaluation C (B'.test i) := {
    lift := (seedR i).lift
    root_lifts := (seedR i).root_lifts
    background := (seedR i).background
    logarithm := (seedR i).logarithm
    background_lift := (seedR i).background_lift
    logarithm_lift := (seedR i).logarithm_lift
    background_identity := (seedR i).background_identity
    logarithm_identity := (seedR i).logarithm_identity
    cutoffDomain := (seedR i).cutoffDomain
    cutoff := (seedR i).cutoff }
  have lifts' (i : ν) : (seed' i).lift = V.mark (B'.test i).path.freeLog := by
    change (seedR i).lift = V.mark (Rr.family.test i).path.freeLog
    rw [(liftsR i).1, pathR i]
    exact tracked₀.lifts i
  obtain ⟨Y, familyY, ownY, growsY, -⟩ := TrackedRays.reply P a rays' rules' angular' taylor' high' seed' lifts'
  have moved : ∀ (B'' : ControlledPacketTests F b (P.working a) ν) (_ : Y.family = B''),
      ∃ E : ∀ i, PacketEvaluation C (B''.test i), Nonempty (DifferentiatedPacketBounds B'' E) ∧
        (∀ i, (E i).lift = V.mark (B''.test i).path.freeLog) ∧
        ∀ L, L.Refines (P.working a) → PacketLabelGrowth B'' E L (growth L) := by
    rintro _ rfl
    exact ⟨Y.evaluation, ⟨Y.bounds⟩, ownY, growsY⟩
  obtain ⟨E', bounds', liftsE', labels'⟩ := moved B' familyY
  have explicit' (i : ν) : ∃ late, ExplicitPath (B'.test i).path late := by
    obtain ⟨late, held⟩ := explicitR i
    exact ⟨late, held.retuneFree _ _⟩
  have power' : ∃ p, 2 < p ∧ p ≤ V.power ∧ ∀ i, (B'.test i).geometry.sidePower = p := by
    obtain ⟨p, large, small, same⟩ := tracked₀.power
    refine ⟨p, large, small, fun i => ?_⟩
    change (Rr.family.test i).geometry.sidePower = p
    rw [(Rr.tests i).sidePower]
    exact same i
  have trackedB' : TrackedMembers V near growth B' E' :=
    ⟨⟨O', _, rays'⟩, explicit', rules', angular', taylor', liftsE', power', labels'⟩
  refine ⟨B', E', bounds', trackedB', Rr.commonBound.le, fun _ _ => le_max_right _ _,
    fun u => (congrArg (fun G : VanishingModulus => G.value u) Rr.geometry_error).le, fun i => ?_, fun i => ?_,
    fun _ => rfl, fun i => ?_,
    fun i j a' pos high u cut => (slowJets i j a' pos (high.trans (le_max_right _ _)) u cut).trans (le_max_right _ _),
    fun e held => commonB e (inThreshold e held), by intro e held; simp [Hth, inThreshold e held], fun i => ?_,
    ⟨O.width, σ, O.width_positive, fun i z low => ?_⟩, fun G hG i u late readyG => ?_, fun i u late readyR => ?_,
    fun i => ?_⟩
  · change (Rr.family.test i).geometry.polylogPower ≤ _
    rw [(Rr.tests i).polylogPower]
    exact Bu.polylog_bound (ap i)
  · change (Rr.family.test i).geometry.bufferPower ≤ _
    rw [(Rr.tests i).bufferPower]
    exact Bu.buffer_bound (ap i)
  · have e := explicitU (ap i) _ (explicitA (index i)) (by rw [anchorBu i]; linarith [anchorLag i])
    rw [← pathR i] at e
    refine (e.mono ?_).retuneFree _ _
    change (Bu.test (ap i)).workingAnchor - (P.working a).backstep ≤
      (Rr.family.test i).workingAnchor - (P.working a).backstep
    rw [anchorBu i, anchorR i]
    linarith
  · change (Rr.family.test i).geometry.sideWeight ≤ side
    rw [(Rr.tests i).sideWeight]
    exact rays.weight (ap i)
  · change z ∈ (Rr.family.test i).ordinary.domain ∧
      ‖deriv (Rr.family.test i).ordinary.value z‖ ≤ σ.value (points i).re
    rw [ordR i, ordinaryBu i, O.test_domain, O.test_value]
    exact ⟨low, slopeσ (point i) z low⟩
  · -- the lifted paths read forward from one unit before their cuts, through a served point at the column
    have late' : (points i).re - lag i - (P.working a).backstep + 1 ≤ u := by
      have h : (Rr.family.test i).workingAnchor - (P.working a).backstep - 1 ≤ u := late
      rw [anchorR i] at h
      linarith
    have e : forward G = ⟨(levelsU G (fun d held => hG d held)).choose.comparisons ++ far.comparisons⟩ := dif_pos hG
    rw [e] at readyG
    obtain ⟨readyL, readyF⟩ := (RateThreshold.ready_append _ _).mp readyG
    have cutC : (A.test (index i)).workingAnchor - RQ.backstep < (points i).re - lag i - (P.working a).backstep - gap := by
      linarith [anchorLag i]
    have stripC : O.start (point i) ≤ (points i).re - lag i - (P.working a).backstep - gap := by
      rw [startO i]
      linarith
    let hereR : RealPoint V.chart A' O far gap := {
      member := point i
      time := u
      lower := (points i).re - lag i - (P.working a).backstep
      before := by linarith
      cut := by
        change (A.test (index i)).workingAnchor - RQ.backstep ≤ (points i).re - lag i - (P.working a).backstep
        linarith
      started := by linarith
      ray := fun t past => by
        have late₀ : (A.test (index i)).workingAnchor - RQ.backstep < t := by linarith
        have h := ((V.chart.real_domain_product _).mp (carried.references (index i) t late₀).1).2
        simp only [packetRealSourcePath, Fin.append_right] at h
        exact h
      ready := readyF
      early_cut := cutC
      early_started := stripC
      early_ray := fun t past => by
        have late₀ : (A.test (index i)).workingAnchor - RQ.backstep < t := cutC.trans past
        have h := ((V.chart.real_domain_product _).mp (carried.references (index i) t late₀).1).2
        simp only [packetRealSourcePath, Fin.append_right] at h
        exact h
      early_ready := by
        have h := slackHg₂ (index i) ((points i).re - lag i) (anchorLag i) (readyHg₂ i)
        rwa [show (points i).re - lag i - ((P.working a).backstep + gap) =
          (points i).re - lag i - (P.working a).backstep - gap by ring] at h }
    let here : AnchoredPoint V.chart A' O far gap ((P.working a).backstep + step) :=
      ⟨hereR, by
        change (A.test (index i)).path.anchor ≤ u
        linarith [lagHalf i, lagBig i], by
        change O.start (point i) ≤ u - ((P.working a).backstep + step)
        rw [startO i]
        linarith⟩
    have readyHere : G.Ready (Bu.test here).path u :=
      (levelsU G (fun d held => hG d held)).choose_spec.2 here readyL
    have lowerS : (points i).re - lag i - (P.working a).backstep ≤ (Bu.test here).geometry.commonStart :=
      (facts here).2.2.2.1
    have beforeS : (Bu.test here).geometry.commonStart < u := (facts here).2.2.2.2.1
    have freeH : (Bu.test here).path.freeLog = (A.test (index i)).path.freeLog := (facts here).2.1
    have freeP : (Bu.test (ap i)).path.freeLog = (A.test (index i)).path.freeLog := (facts (ap i)).2.1
    have ordH : (Bu.test here).ordinary = (Bu.test (ap i)).ordinary :=
      (facts here).2.2.1.trans (facts (ap i)).2.2.1.symm
    have agree : AgreesAfter (Bu.test (ap i)).path (Bu.test here).path (Bu.test here).geometry.commonStart := by
      refine AgreesAfter.of_backgrounds (freeH.trans freeP.symm) ((pathsU here).1.trans (pathsU (ap i)).1.symm)
        ((pathsU here).2.1.trans (pathsU (ap i)).2.1.symm)
        (fun l => ((pathsU here).2.2.1 l).trans ((pathsU (ap i)).2.2.1 l).symm) (fun v past => ?_) ?_ ?_
      · have bHere := (refs here v (by rw [← (Bu.test here).geometry_backstep]; exact past)).2
        have bAp := (refs (ap i) v (by rw [anchorBu i]; linarith)).2
        rw [bHere, bAp, packetRealSourcePath_congr (freeH.trans freeP.symm) ordH v]
      · exact ((pathsU (ap i)).2.2.2.trans ((A.test (index i)).path_backstep.trans (by linarith [anchorLag i]))).trans
          lowerS
      · exact ((pathsU here).2.2.2.trans ((A.test (index i)).path_backstep.trans (by linarith [anchorLag i]))).trans
          lowerS
    have readyP : G.Ready (Bu.test (ap i)).path u := (agree.ready beforeS G).mp readyHere
    intro d held
    rw [d.1.eval_eq_of_clockFree (P := (B'.test i).path) (Q := (Bu.test (ap i)).path) (hG d held).clockFree
      (by change (Rr.family.test i).path.referenceLog = _; rw [pathR i])]
    exact readyP d held
  · -- the logarithms at most twice the speeds after the starts of the lifted tests
    have h : (B'.test i).geometry.commonStart = (points i).re - lag i + 2 - (P.working a).backstep := by
      rw [(B'.test i).geometry_backstep]
      change (Rr.family.test i).workingAnchor - _ = _
      rw [anchorR i]
    rw [h] at late
    have freeP' : (Bu.test (ap i)).path.freeLog = (A'.test (point i)).path.freeLog := (facts (ap i)).2.1
    intro l
    refine ratesHr (point i) ((points i).re - lag i - (P.working a).backstep) u (B'.test i).path (by linarith)
      (by change (A.test (index i)).workingAnchor - RQ.backstep ≤ _; linarith [anchorLag i])
      (by rw [startO i]; linarith) (fun t past => ?_) readyR
      (by change (Rr.family.test i).path.freeLog = _; rw [pathR i]; exact freeP')
      (by change (Rr.family.test i).path.start ≤ _; rw [pathR i]; exact (pathsU (ap i)).2.2.2) (fun v past => ?_) l
    · have late₀ : (A.test (index i)).workingAnchor - RQ.backstep < t := by linarith [anchorLag i]
      have h := ((V.chart.real_domain_product _).mp (carried.references (index i) t late₀).1).2
      simp only [packetRealSourcePath, Fin.append_right] at h
      exact h
    · have bAp := (refs (ap i) v (by rw [anchorBu i]; exact past)).2
      change (Rr.family.test i).path.referenceBackground v = _
      rw [pathR i, bAp]
      congr 1
      simp only [packetRealSourcePath, freePathInput, freeP', ordinaryBu i]
      rw [O.test_reference]
  · obtain ⟨whole, free, ordinary, lowerB, beforeB, joinsB, powerB⟩ := facts (ap i)
    change (Bu.test (ap i)).path.freeLog = (A.test (index i)).path.freeLog at free
    change (Bu.test (ap i)).ordinary = O.test (P.working a).jetOrder (point i) at ordinary
    have value : (Bu.test (ap i)).ordinary.value (points i) = (A.test (index i)).ordinary.value (points i) := by
      rw [ordinary, O.test_value]
      exact (hits (point i)).2
    have jetsB (e : ℕ) (low : e < 11) (j : Fin n) :
        realJet e (fun u => ((Bu.test (ap i)).ordinary.real_reference u j : ℂ)) (points i).re =
          realJet e (fun u => ((A.test (index i)).ordinary.real_reference u j : ℂ)) (points i).re := by
      rw [ordinary, O.test_reference]
      exact stripJets (point i) e low j
    have backB := (Bu.test (ap i)).geometry_backstep
    have servedBefore : (Bu.test (ap i)).geometry.commonStart < (points i).re := by
      rw [exactAt i]
      linarith [(P.working a).backstep_positive, lag0 i]
    have cutB : (Bu.test (ap i)).workingAnchor - (P.working a).backstep < (points i).re := by
      rw [← backB]
      exact servedBefore
    -- the backgrounds, the logarithms and the rates at the column
    have background := referenceBackground_jets_eq V.chart (Bu.test (ap i)) (A.test (index i)) free cutB (cutA i)
      (fun t past => (refs (ap i) t past).2) (fun t past => (carried.references (index i) t past).2)
      (carried.references (index i) _ (cutA i)).1 (r := 10) fun e low j => jetsB e (by omega) j
    have startPB : (Bu.test (ap i)).path.start < (points i).re :=
      (Bu.test (ap i)).path_backstep.trans_lt cutB
    have startPA : (A.test (index i)).path.start < (points i).re := (A.test (index i)).path_backstep.trans_lt (cutA i)
    have same (l : Fin m) := FreePath.log_rate_eq_at (Bu.test (ap i)).path (A.test (index i)).path free startPB startPA
      (fun l => realJet_zero_eq (background 0 (by norm_num) l)) (fun l => realJet_one_eq (background 1 (by norm_num) l)) l
    have readyBu : Bu.threshold.Ready (Bu.test (ap i)).path (points i).re := fun d held => by
      rw [rateGap_eval_at (commonB d held) same]
      exact readyB i d held
    have source : packetRealSourcePath (Bu.test (ap i)) (points i).re =
        packetRealSourcePath (A.test (index i)) (points i).re := by
      unfold packetRealSourcePath
      rw [free]
      congr 1
      funext j
      exact realJet_zero_eq (jetsB 0 (by norm_num) j)
    have wider : WiderGeometryAt (A.test (index i)) (Bu.test (ap i)).geometry (points i).re c e 8 := by
      refine ⟨free, servedBefore, ?_, fun j => (same j).1, fun j => (same j).2, ?_, rays.buffer (ap i), ?_, ?_, ?_, ?_⟩
      · exact (Bu.geometry_error_bound (ap i) _ cutB.le).trans (errorSmall _ (bigU i).le)
      · exact (Bu.geometry_bound (ap i)).trans (le_max_right _ _)
      · exact ((rays.weight (ap i)).trans sideQ).trans (A.test (index i)).side_weight_guard
      · rw [powerB]
        exact carried.side_power (index i)
      · intro j
        rw [joinsB]
        refine ⟨?_, Finset.single_le_sum (fun l _ => ((P.working a).maximumJoinEpsilon_positive l).le) (Finset.mem_univ j)⟩
        have := (A.test (index i)).join_epsilon_guard j
        linarith [joinsQ j]
      · intro sign j zero
        have served := rays.first (ap i) sign j zero (points i).re servedBefore
        have own := thinFar (index i) sign j zero _ (anchorPoint i) (anchorAt i) (readyHt i)
        rw [(same j).2, source, free] at served
        have rate := (A.test (index i)).geometry.rates_positive sign j (points i).re
          (by rw [(A.test (index i)).geometry.common_start]; exact startA i)
        have deep := rays.positive (ap i) (points i).re servedBefore
        rw [source, free] at deep
        have least := lt_min (one_div_pos.mpr rate) deep
        have exp := Real.exp_lt_exp.mpr (bigD i)
        rw [Real.exp_log Dpos] at exp
        refine served.trans (le_trans ?_ own)
        rw [neg_le_neg_iff]
        exact div_le_div_of_nonneg_left least.le Dpos (by linarith)
    have value₂ : (Bu.test (ap i)).ordinary.value (seconds i) = (A.test (index i)).ordinary.value (seconds i) := by
      rw [ordinary, O.test_value]
      exact (hits₂ (point i)).2
    have pointsBu : ∀ sign j, points i ∈ ((A.test (index i)).geometry.room sign j).domain →
        points i ∈ ((Bu.test (ap i)).geometry.room sign j).domain :=
      bands (index i) (points i) (cutA i).le (startA i) (readyHb i) (Bu.test (ap i)) (Bu.backgroundControl (ap i))
        (fun sign j l _ held => Bu.background_domain (ap i) sign j l held) (Bu.background_value (ap i))
        (Bu.background_reference (ap i)) (fun sign j l => (Bu.background_bound (ap i) sign j l).trans (le_max_right _ _))
        cutB.le wider (fun e low l => (background e low l).symm)
    have secondsBu : ∀ sign j, seconds i ∈ ((A.test (index i)).geometry.room sign j).domain →
        seconds i ∈ ((Bu.test (ap i)).geometry.room sign j).domain := by
      have re := vertical i
      exact bands (index i) (seconds i) (by rw [re]; exact (cutA i).le) (by rw [re]; exact startA i)
        (by rw [re]; exact readyHb i) (Bu.test (ap i)) (Bu.backgroundControl (ap i))
        (fun sign j l _ held => Bu.background_domain (ap i) sign j l held) (Bu.background_value (ap i))
        (Bu.background_reference (ap i)) (fun sign j l => (Bu.background_bound (ap i) sign j l).trans (le_max_right _ _))
        (by rw [re]; exact cutB.le) (by rw [re]; exact wider) (by rw [re]; exact fun e low l => (background e low l).symm)
    have cutLate : (Bu.test (ap i)).workingAnchor + 2 - (P.working a).backstep < (points i).re := by
      rw [anchorBu i]
      linarith [lagBig i]
    have readyB' : B'.threshold.Ready (B'.test i).path (points i).re := fun d held => by
      rw [d.1.eval_eq_of_clockFree (P := (B'.test i).path) (Q := (Bu.test (ap i)).path)
        (commonB d (inThreshold d held)).clockFree (by change (Rr.family.test i).path.referenceLog = _; rw [pathR i])]
      exact readyBu d (inThreshold d held)
    refine ⟨by change (Rr.family.test i).path.freeLog = _; rw [pathR i]; exact free,
      by change (Rr.family.test i).path.domain = univ; rw [pathR i]; exact whole, ?_,
      by change (Rr.family.test i).ordinary.value (points i) = _; rw [ordR i]; exact value, ?_,
      by change (Rr.family.test i).ordinary.value (seconds i) = _; rw [ordR i]; exact value₂,
      fun e low j => by
        change realJet e (fun u => ((Rr.family.test i).ordinary.real_reference u j : ℂ)) (points i).re = _
        rw [ordR i]
        exact jetsB e low j,
      anchorR i, readyB', fun sign j here => ?_, fun sign j here => ?_, fun d M held z => ?_, fun u => ?_⟩
    · change points i ∈ (Rr.family.test i).ordinary.domain
      rw [ordR i, ordinary, O.test_domain]
      exact (hits (point i)).1
    · change seconds i ∈ (Rr.family.test i).ordinary.domain
      rw [ordR i, ordinary, O.test_domain]
      exact (hits₂ (point i)).1
    · change points i ∈ ((Rr.family.test i).geometry.room sign j).domain
      rw [(Rr.tests i).domains sign j]
      exact ⟨pointsBu sign j here, cutLate⟩
    · change seconds i ∈ ((Rr.family.test i).geometry.room sign j).domain
      rw [(Rr.tests i).domains sign j]
      refine ⟨secondsBu sign j here, ?_⟩
      show (Bu.test (ap i)).workingAnchor + 2 - (P.working a).backstep < (seconds i).re
      rw [vertical i]
      exact cutLate
    · change OrdinaryConstraint b M ((Rr.family.test i).ordinary.value z)
      rw [ordR i, ordinary, O.test_value]
      exact affine (point i) d M held z
    · change (Rr.family.test i).ordinary.value u = complexify ((Rr.family.test i).ordinary.real_reference u)
      rw [ordR i]
      refine (Bu.test (ap i)).ordinary.real_agreement u ?_
      rw [ordinary, O.test_domain]
      change |(u : ℂ).im| < O.width
      rw [Complex.ofReal_im, abs_zero]
      exact O.width_positive

#print axioms exists_servedLiftTwo_anchored

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near box : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {ι : Type}

/-- Reanchor and retune the admitted lift before reading the answer. The
marked sample has the same input and lies strictly after the reading cut. -/
theorem TrackedRays.reanchor_reserved (P : PreparedScalarAnswers V.carrier C growth) (a : P.Answer)
    {B : ControlledPacketTests F b (P.admission a) ι} {O : StripTests n b ι} (T : TrackedRays V near B O box)
    (rules : ∀ i, ExplicitRulesTo (B.test i).path ((B.test i).workingAnchor - (P.admission a).backstep))
    (explicit : ∀ i, ∃ t, ExplicitPath (B.test i).path t)
    (angular : B.InAngularRooms) (taylor : Nonempty (OrdinaryTaylorControl B (P.admission a).taylorOrder))
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power) (power : ∀ i, (B.test i).geometry.sidePower = p)
    (seed : ∀ i, PacketFlagEvaluation C (B.test i))
    (lifts : ∀ i, (seed i).lift = V.mark (B.test i).path.freeLog)
    (shift : ι → ℝ) (later : ∀ i, (B.test i).workingAnchor ≤ shift i) (far : ∀ i, 2 ≤ shift i)
    (clock : ∀ e ∈ B.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor)
    (μ : VanishingModulus)
    (slow : ∀ i j r, 0 < r → r ≤ max (P.admission a).jetOrder (P.admission a).taylorOrder → ∀ u : ℝ,
      shift i - (P.admission a).backstep ≤ u →
      ‖realJet r (fun v => ((B.test i).ordinary.real_reference v j : ℂ)) u‖ ≤ μ.value u)
    (sample : ι → ℂ) (clear : ∀ i, shift i - (P.working a).backstep < (sample i).re) :
    ∃ B' : ControlledPacketTests F b (P.admission a) ι,
      (∀ i, (B'.test i).path.anchor = shift i) ∧
      (∀ i, ((P.reading a B').test i).input (sample i) = (B.test i).input (sample i)) ∧
      (∀ i, ((P.reading a B').test i).geometry.commonStart < (sample i).re) ∧
      ∃ E : ∀ i, PacketEvaluation C ((P.reading a B').test i),
        Nonempty (DifferentiatedPacketBounds (P.reading a B') E) ∧
        TrackedMembers V near growth (P.reading a B') E ∧
        ∀ i, (E i).lift = (seed i).lift := by
  obtain ⟨R, flags, rooms, bound, _, marks⟩ :=
    contextTests_reanchor_at_order B angular seed taylor shift later
  have farR (i : ι) : 2 ≤ (R.family.test i).workingAnchor := (R.tests i).anchor.symm ▸ far i
  have clockR : ∀ e ∈ R.family.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor :=
    fun e h => clock e (R.threshold ▸ h)
  have slowR (i : ι) (j : Fin n) (r : ℕ) (positive : 0 < r)
      (order : r ≤ max (P.admission a).jetOrder (P.admission a).taylorOrder)
      (u : ℝ) (past : (R.family.test i).workingAnchor - (P.admission a).backstep ≤ u) :
      ‖realJet r (fun v => ((R.family.test i).ordinary.real_reference v j : ℂ)) u‖ ≤ μ.value u := by
    rw [(R.tests i).ordinary]
    rw [(R.tests i).anchor] at past
    exact slow i j r positive order u past
  let B' := R.family.retuneLater farR clockR μ
    (fun i j r positive order u past => slowR i j r positive (order.trans (le_max_left _ _)) u past)
  have raysR : TrackedRays V near R.family O box := T.of_later (fun i => (R.tests i).path)
    (fun i => (R.tests i).ordinary.trans (T.ordinary i))
    (fun i => by rw [(R.tests i).anchor]; exact sub_le_sub_right (later i) _)
  have rays' : TrackedRays V near B' O box :=
    ⟨raysR.whole, raysR.references, raysR.compact, raysR.inside, raysR.range,
      raysR.slow, raysR.ordinary, raysR.started⟩
  have explicit' (i : ι) : ∃ t, ExplicitPath (B'.test i).path t := by
    obtain ⟨t, h⟩ := explicit i
    rw [← (R.tests i).path] at h
    exact ⟨t, h.retuneFree _ _⟩
  have rules' (i : ι) : ExplicitRulesTo (B'.test i).path ((B'.test i).workingAnchor - (P.admission a).backstep) := by
    have old := rules i
    rw [← (R.tests i).path] at old
    have moved := old.mono (show (B.test i).workingAnchor - (P.admission a).backstep ≤
        (R.family.test i).workingAnchor - (P.admission a).backstep by
      rw [(R.tests i).anchor]
      exact sub_le_sub_right (later i) _)
    exact moved.retuneFree _ _
  have angular' : B'.InAngularRooms := by
    obtain ⟨q, side, inRooms⟩ := rooms
    exact ⟨q, side, inRooms⟩
  have taylor' : Nonempty (OrdinaryTaylorControl B' (P.admission a).taylorOrder) := by
    obtain ⟨H⟩ := bound
    exact ⟨⟨H.constant, H.constant_positive, fun _ => μ, H.real_jet_bound,
      fun _ i j r positive order u _ past _ => slowR i j r positive (order.trans (le_max_right _ _)) u past,
      H.comparison⟩⟩
  let flags' (i : ι) : PacketFlagEvaluation C (B'.test i) :=
    { lift := (flags i).lift
      root_lifts := (flags i).root_lifts
      background := (flags i).background
      logarithm := (flags i).logarithm
      background_lift := (flags i).background_lift
      logarithm_lift := (flags i).logarithm_lift
      background_identity := (flags i).background_identity
      logarithm_identity := (flags i).logarithm_identity
      cutoffDomain := (flags i).cutoffDomain
      cutoff := (flags i).cutoff }
  have lifts' (i : ι) : (flags' i).lift = V.mark (B'.test i).path.freeLog := by
    change (flags i).lift = V.mark (R.family.test i).path.freeLog
    rw [(marks i).1, (R.tests i).path]
    exact lifts i
  obtain ⟨E, bounds, tracked⟩ := TrackedRays.members_of_reserved P a rays' rules' explicit' angular' taylor' low high
    (fun i => (R.tests i).sidePower.trans (power i)) flags' lifts'
  refine ⟨B', fun i => (R.tests i).anchor, fun i => ?_, fun i => ?_, E, bounds, tracked, fun i => ?_⟩
  · change (R.family.test i).input (sample i) = (B.test i).input (sample i)
    exact congrFun (R.tests i).input (sample i)
  · rw [((P.reading a B').test i).geometry_backstep]
    change (R.family.test i).workingAnchor - (P.working a).backstep < (sample i).re
    rw [(R.tests i).anchor]
    exact clear i
  · rw [tracked.lifts i, lifts i]
    change V.mark (R.family.test i).path.freeLog = V.mark (B.test i).path.freeLog
    rw [(R.tests i).path]

#print axioms TrackedRays.reanchor_reserved

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
