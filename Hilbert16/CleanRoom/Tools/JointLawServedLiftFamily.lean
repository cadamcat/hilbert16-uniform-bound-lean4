import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.PreparedEntireFreePath
import Hilbert16.CleanRoom.Calculus.PreparedFreeClockOrder
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.RayAgreement
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawBoundedRoomRays
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.RequestRooms.AngularRooms
/-! # The served and tracked family at all far real points of strip tests

A room service serves a request along the far real rays of strip tests over a family explicit from its cuts, with the
bounds of the rooms. The served tests are carried to the entire continuations of their paths, where they are tracked
over whole paths, explicit from a later column on, and an answer of the request replies on them with the family itself.
The family is indexed by all far real points, so its controls are fixed before any choice of points.
Source: `02-flags.tex:288–364,581–697`; `03-separation.tex:78–112,191–205`; `04-calculus.tex:34–77,223–241,663–694,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.RateFamilyPreparation
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {W : PacketRequest m n k b} {ι κ : Type}
  {V : ServedChart C} {near : Set (ComplexSpace n)} {O : StripTests n b ι} {box : Set (ComplexSpace n)}

set_option maxHeartbeats 1000000 in
/-- The rooms of a chart along far real rays, carried to other path objects with the same free logarithms, anchors and marks,
and with the same backgrounds after the starts of the rooms, with the carried tests themselves.
Source: `02-flags.tex:288–364,581–697`; `03-separation.tex:78–112`; `04-calculus.tex:34–77,223–241,663–694,795–855`. -/
theorem _root_.Hilbert16.CleanRoom.PointRays.exists_trackedRays_tests {n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {A₁ : ControlledPacketTests F b₁ R₁ ι} {far : RateThreshold m} {gap : ℝ} {κ₀ : Type}
    {pt : κ₀ → RealPoint V.chart A₁ O far gap} (Y : PointRays V.chart V.mark V.power W A₁ O far pt)
    (compact : IsCompact box) (inside : box ⊆ near) (range : ∀ i, MapsTo (O.value i) (interpolationStrip O.width) box)
    (slow : O.SlowAfter O.start) (point : κ → κ₀)
    (Q : κ → FreePath F)
    (agrees : ∀ a, AgreesAfter (Y.actual.test (point a)).path (Q a) (Y.actual.test (point a)).geometry.commonStart)
    (start : ∀ a, (Q a).start ≤ (Y.actual.test (point a)).geometry.commonStart) (whole : ∀ a, (Q a).domain = univ) :
    ∃ (B : ControlledPacketTests F b W κ) (E : ∀ a, PacketFlagEvaluation C (B.test a)),
      TrackedRays V near B (O.reindex fun a => (pt (point a)).member) box ∧ B.InAngularRooms ∧
        Nonempty (OrdinaryTaylorControl B W.taylorOrder) ∧ CommonFar B B.threshold ∧
        ∀ a, B.test a = (Y.actual.test (point a)).onRay (agrees a) (start a) (whole a) ∧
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
      exact (pt (point a)).started.trans (Y.started (point a))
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
  · exact ⟨test a, lifts a⟩

/-- Serve the chosen admission before evaluating any of its answers. -/
theorem exists_servedTrackedAdmissionWith (S : RoomService V near) {depth : RayDepth V.chart} (anchors : PacketRegimeWitness C₀) :
    ∃ jets₂ : ℕ, ∀ (admission : PacketRequest m n k b) {jets₁ : ℕ},
      ServesRoomsOwn V.chart V.mark V.order V.power near depth jets₁ admission →
      admission.ordinary.larger ⊆ near →
      ∃ (side lead gap : ℝ), 0 ≤ lead ∧ 0 ≤ gap ∧ ∀ {R₁ : PacketRequest m n k b} {ι : Type}
        (A : ControlledPacketTests F b R₁ ι), max jets₂ (2 * jets₁ + 2) ≤ R₁.jetOrder →
        max jets₂ (2 * jets₁ + 2) ≤ R₁.taylorOrder →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) → ∀ step : ℝ, lead < step →
        ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ admission.ordinary.larger →
          (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) → O.SlowAfter O.start →
          ∃ far : RateThreshold m, CommonFar A far ∧ ∃ (D : ℝ) (B : ControlledPacketTests F b admission
            (AnchoredPoint V.chart A O far gap (admission.backstep + step))) (seed : ∀ p, PacketFlagEvaluation C (B.test p)),
            0 < D ∧ TrackedRays V near B (O.reindex fun p => p.1.member) box ∧
            B.InAngularRooms ∧ Nonempty (OrdinaryTaylorControl B admission.taylorOrder) ∧
            (∀ p, ∃ late, ExplicitPath (B.test p).path late) ∧
            (∀ p, (seed p).lift = V.mark (B.test p).path.freeLog) ∧
            CommonFar B B.threshold ∧ RaysBounded B side depth D ∧ FrameReferences V.chart B ∧
            (∀ p, (B.test p).path.anchor = (A.test p.1.member).path.anchor ∧
              (B.test p).path.uncappedAnchor = freeMarks (A.test p.1.member).path ∧
              (∀ l, (B.test p).path.referenceLog (F.freeNode l) = (A.test p.1.member).path.referenceLog (F.freeNode l)) ∧
              (B.test p).path.start ≤ (A.test p.1.member).path.start) ∧
            (∀ late : RateThreshold m, CommonFar A late → ∃ late' : RateThreshold m, CommonFar A late' ∧
              ∀ p, late'.Ready (A.test p.1.member).path p.1.time → late.Ready (B.test p).path p.1.time) ∧
            (∀ p, (B.test p).path.domain = univ ∧ (B.test p).path.freeLog = (A.test p.1.member).path.freeLog ∧
              (B.test p).ordinary = O.test admission.jetOrder p.1.member ∧
              p.1.lower ≤ (B.test p).geometry.commonStart ∧ (B.test p).geometry.commonStart < p.1.time ∧
              (B.test p).geometry.epsilon = admission.maximumJoinEpsilon ∧ (B.test p).geometry.sidePower = V.power) ∧
            (∀ p (cut : ℝ), ExplicitPath (A.test p.1.member).path cut →
              cut ≤ (B.test p).workingAnchor - admission.backstep →
              ExplicitPath (B.test p).path ((B.test p).workingAnchor - admission.backstep)) ∧
            ∃ start : RateThreshold m, CommonFar A start ∧
              ∀ p : AnchoredPoint V.chart A O far gap (admission.backstep + step),
                (A.test p.1.member).workingAnchor - R₁.backstep < p.1.lower →
                p.1.lower ≤ p.1.time - admission.backstep - step →
                start.Ready (A.test p.1.member).path p.1.lower →
                start.Ready (A.test p.1.member).path (p.1.time - admission.backstep) →
                (B.test p).geometry.commonStart = p.1.time - admission.backstep := by
  obtain ⟨jets₂, raysW⟩ := roomRaysBounded_of_ordersWith (mark := V.mark) (depth := depth) S.neighbourhood
    (S.slow V.order) V.room anchors
  refine ⟨jets₂, fun admission {jets₁} serves within => ?_⟩
  obtain ⟨side, lead, gap, lead0, gap0, rays⟩ := raysW serves
  refine ⟨side, lead, gap, lead0, gap0, fun A jetOrder taylorOrder explicitA step leadStep O box compact fit range flat => ?_⟩
  obtain ⟨far, common, X, D, positive, bounded, -, startAt, commonStartAt, exact⟩ :=
    rays A jetOrder taylorOrder explicitA step leadStep O box compact (fit.trans within) fit range flat
  have tunedX (p : AnchoredPoint V.chart A O far gap (admission.backstep + step)) : CleanRoom.TunedFreeRules (X.actual.test p).path :=
    (explicitA p.1.member).tuned.of_freeMarks (X.free_log p) (X.anchor p) (X.marks p) (X.free_reference p)
  let Q (p : AnchoredPoint V.chart A O far gap (admission.backstep + step)) : FreePath F :=
    FreePath.entireContinuation (X.actual.test p).path (tunedX p).follows
  have agrees (p : AnchoredPoint V.chart A O far gap (admission.backstep + step)) :
      AgreesAfter (X.actual.test p).path (Q p) (X.actual.test p).geometry.commonStart :=
    ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have start (p : AnchoredPoint V.chart A O far gap (admission.backstep + step)) : (Q p).start ≤ (X.actual.test p).geometry.commonStart :=
    (X.actual.test p).path_backstep.trans (X.actual.test p).geometry_backstep.ge
  obtain ⟨B, seed, raysB, angular, taylor, commonB, data⟩ := X.exists_trackedRays_tests compact (fit.trans within) range
    flat id Q agrees start (fun _ => rfl)
  have freeB (p : AnchoredPoint V.chart A O far gap (admission.backstep + step)) :
      (B.test p).path.freeLog = (A.test p.1.member).path.freeLog := by
    rw [(data p).1]
    exact X.free_log p
  -- the served paths follow the explicit rules of their members down to their own cuts
  have rulesB (p : AnchoredPoint V.chart A O far gap (admission.backstep + step)) :
      ExplicitRulesTo (B.test p).path ((B.test p).workingAnchor - admission.backstep) := by
    have served : ExplicitRulesTo (X.actual.test p).path ((X.actual.test p).workingAnchor - admission.backstep) :=
      ((explicitA p.1.member).rulesTo.of_freeMarks (X.free_log p) (X.anchor p) (X.marks p) (X.free_reference p)
        (fun l => Hilbert16.CleanRoom.FreePath.monotoneOn_freeReferenceLog _ (explicitA p.1.member).rulesTo.tuned.follows l)
        (A.test p.1.member).path_backstep).mono
        ((p.1.cut.trans (X.started p)).trans_eq (X.actual.test p).geometry_backstep)
    rw [(data p).1]
    exact served
  have powerB (p : AnchoredPoint V.chart A O far gap (admission.backstep + step)) : (B.test p).geometry.sidePower = V.power := by
    rw [(data p).1]
    exact X.side_power p
  have seedLifts (p : AnchoredPoint V.chart A O far gap (admission.backstep + step)) : (seed p).lift = V.mark (B.test p).path.freeLog := by
    rw [(data p).2, freeB p]
    exact X.lifts p
  have explicit (p : AnchoredPoint V.chart A O far gap (admission.backstep + step)) : ∃ late, ExplicitPath (B.test p).path late := by
    refine ExplicitPath.of_tuned (by obtain ⟨S, q, B', t, r, s, -⟩ := rulesB p; exact ⟨S, q, B', t, r, s⟩)
      (fun i dependent => ?_) fun j => ?_
    · rw [(data p).1]
      change (X.actual.test p).path.uncappedAnchor i = none
      rw [X.marks p]
      unfold freeMarks
      exact ite_eq_right_iff.mpr fun used => (dependent used).elim
    · obtain ⟨e, used, name⟩ := B.logarithm_comparisons j
      have h := B.comparisons_diverge p e used
      rw [name] at h
      exact h
  refine ⟨far, common, D, B, seed, positive, raysB, angular, taylor, explicit, seedLifts, commonB, ⟨fun p => ?_, fun p => ?_, fun p u past => ?_,
    fun p sign j zero u past => ?_⟩, raysB.references, fun p => ⟨?_, ?_, ?_, ?_⟩, fun late commonLate => ?_,
    fun p => ⟨raysB.whole p, freeB p, ?_, ?_, ?_, ?_, powerB p⟩,
    fun p _ _ _ => rulesB p, startAt, commonStartAt, fun p cut low readyLow readyStart => ?_⟩
  · rw [(data p).1]
    exact bounded.weight p
  · rw [(data p).1]
    exact bounded.buffer p
  · rw [(data p).1] at past ⊢
    exact bounded.positive p u past
  · rw [(data p).1] at past ⊢
    exact bounded.first p sign j zero u past
  · rw [(data p).1]
    exact X.anchor p
  · rw [(data p).1]
    exact X.marks p
  · rw [(data p).1]
    exact X.free_reference p
  · rw [(data p).1]
    exact X.path_start p
  · obtain ⟨late', commonLate', pays⟩ := X.levels late commonLate
    refine ⟨late', commonLate', fun p ready => ?_⟩
    rw [(data p).1]
    exact ((agrees p).ready (X.before p) late).mpr (pays p ready)
  · rw [(data p).1]
    exact X.ordinary p
  · rw [(data p).1]
    exact X.started p
  · rw [(data p).1]
    exact X.before p
  · rw [(data p).1]
    exact X.joins p
  · rw [(data p).1]
    exact exact p cut low readyLow readyStart

/-- A room service with a given depth of its first rooms serves a request along the far real rays of strip tests over a family
explicit from its cuts. The served tests, carried to
the entire continuations of their paths, are tracked over whole paths and explicit from a later column on; an answer of
the request replies on them with the family itself, at the marks of the chart.
Source: `02-flags.tex:288–364,581–697`; `03-separation.tex:78–112,191–205`; `04-calculus.tex:34–77,223–241,663–694,795–855`. -/
theorem exists_servedTrackedWith (S : RoomService V near) {depth : RayDepth V.chart} (anchors : PacketRegimeWitness C₀)
    {growth : PacketRequest m n k b → ℝ} (P : ScalarAnswers V.carrier C growth) :
    ∃ jets₂ : ℕ, ∀ (a : P.Answer) {jets₁ : ℕ},
      ServesRoomsOwn V.chart V.mark V.order V.power near depth jets₁ (P.working a) →
      (P.working a).ordinary.larger ⊆ near →
      ∃ (side lead gap : ℝ), 0 ≤ lead ∧ 0 ≤ gap ∧ ∀ {R₁ : PacketRequest m n k b} {ι : Type}
        (A : ControlledPacketTests F b R₁ ι), max jets₂ (2 * jets₁ + 2) ≤ R₁.jetOrder →
        max jets₂ (2 * jets₁ + 2) ≤ R₁.taylorOrder →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) → ∀ step : ℝ, lead < step →
        ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ (P.working a).ordinary.larger →
          (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) → O.SlowAfter O.start →
          ∃ far : RateThreshold m, CommonFar A far ∧ ∃ (D : ℝ) (B : ControlledPacketTests F b (P.working a)
            (AnchoredPoint V.chart A O far gap ((P.working a).backstep + step))) (E : ∀ p, PacketEvaluation C (B.test p)),
            0 < D ∧ Nonempty (DifferentiatedPacketBounds B E) ∧ TrackedMembers V near growth B E ∧
            CommonFar B B.threshold ∧ RaysBounded B side depth D ∧ FrameReferences V.chart B ∧
            (∀ p, (B.test p).path.anchor = (A.test p.1.member).path.anchor ∧
              (B.test p).path.uncappedAnchor = freeMarks (A.test p.1.member).path ∧
              (∀ l, (B.test p).path.referenceLog (F.freeNode l) = (A.test p.1.member).path.referenceLog (F.freeNode l)) ∧
              (B.test p).path.start ≤ (A.test p.1.member).path.start) ∧
            (∀ late : RateThreshold m, CommonFar A late → ∃ late' : RateThreshold m, CommonFar A late' ∧
              ∀ p, late'.Ready (A.test p.1.member).path p.1.time → late.Ready (B.test p).path p.1.time) ∧
            (∀ p, (B.test p).path.domain = univ ∧ (B.test p).path.freeLog = (A.test p.1.member).path.freeLog ∧
              (B.test p).ordinary = O.test (P.working a).jetOrder p.1.member ∧
              p.1.lower ≤ (B.test p).geometry.commonStart ∧ (B.test p).geometry.commonStart < p.1.time ∧
              (B.test p).geometry.epsilon = (P.working a).maximumJoinEpsilon ∧ (B.test p).geometry.sidePower = V.power) ∧
            (∀ p (cut : ℝ), ExplicitPath (A.test p.1.member).path cut →
              cut ≤ (B.test p).workingAnchor - (P.working a).backstep →
              ExplicitPath (B.test p).path ((B.test p).workingAnchor - (P.working a).backstep)) ∧
            ∃ start : RateThreshold m, CommonFar A start ∧
              ∀ p : AnchoredPoint V.chart A O far gap ((P.working a).backstep + step),
                (A.test p.1.member).workingAnchor - R₁.backstep < p.1.lower →
                p.1.lower ≤ p.1.time - (P.working a).backstep - step →
                start.Ready (A.test p.1.member).path p.1.lower →
                start.Ready (A.test p.1.member).path (p.1.time - (P.working a).backstep) →
                (B.test p).geometry.commonStart = p.1.time - (P.working a).backstep := by
  obtain ⟨jets, produce⟩ := exists_servedTrackedAdmissionWith S (depth := depth) anchors
  refine ⟨jets, fun a {jets₁} service within => ?_⟩
  obtain ⟨side, lead, gap, lead0, gap0, chooseTests⟩ := produce (P.working a) service within
  refine ⟨side, lead, gap, lead0, gap0, fun A jet taylorOrder explicitA step leadStep O box compact fit range slow => ?_⟩
  obtain ⟨far, common, D, B, seed, positive, rays, angular, taylor, explicit, seedLifts, numerical, bounded,
    references, anchorsAt, transfer, facts, rules, starts⟩ :=
    chooseTests A jet taylorOrder explicitA step leadStep O box compact fit range slow
  have rule (i) := rules i _ (explicitA i.1.member)
    ((i.1.cut.trans (facts i).2.2.2.1).trans_eq (B.test i).geometry_backstep)
  have power (i) := (facts i).2.2.2.2.2.2
  obtain ⟨Oread, eq, own, grows, -⟩ := TrackedRays.reply P a rays rule angular taylor (fun i => (power i).le) seed seedLifts
  have held : TrackedMembers V near growth Oread.family Oread.evaluation :=
    ⟨⟨_, box, eq.symm ▸ rays⟩, eq.symm ▸ explicit, eq.symm ▸ rule, eq.symm ▸ angular,
      eq.symm ▸ taylor, own, ⟨V.power, V.room, le_rfl, fun i => (Oread.side_power i).trans (power i)⟩, grows⟩
  have moved : ∀ (B' : ControlledPacketTests F b (P.working a)
      (AnchoredPoint V.chart A O far gap ((P.working a).backstep + step))) (_ : Oread.family = B'),
      ∃ E : ∀ i, PacketEvaluation C (B'.test i), Nonempty (DifferentiatedPacketBounds B' E) ∧
        TrackedMembers V near growth B' E := by
    rintro _ rfl
    exact ⟨Oread.evaluation, ⟨Oread.bounds⟩, held⟩
  obtain ⟨E, bounds, tracked⟩ := moved B eq
  exact ⟨far, common, D, B, E, positive, bounds, tracked, numerical, bounded, references,
    anchorsAt, transfer, facts, rules, starts⟩

#print axioms exists_servedTrackedAdmissionWith
#print axioms PointRays.exists_trackedRays_tests
/-- A room service with a given depth of its first rooms serves a request along the far real rays of strip tests over a
family explicit from its cuts, at some number of jets. Source: `02-flags.tex:288–364,581–697`; `03-separation.tex:78–112,191–205`;
`04-calculus.tex:34–77,223–241,663–694,795–855`. -/
theorem exists_servedTracked (S : RoomService V near) {depth : RayDepth V.chart}
    {ceiling : ℕ → Fin m → ℝ}
    (serve : ∀ W : PacketRequest m n k b, BelowCeilings ceiling W →
      ServesRoomsIn V.chart V.mark V.order V.power near depth W) (anchors : PacketRegimeWitness C₀)
    {growth : PacketRequest m n k b → ℝ} (P : ScalarAnswers V.carrier C growth) (a : P.Answer)
    (within : (P.working a).ordinary.larger ⊆ near) (below : BelowCeilings ceiling (P.working a)) :
    ∃ (jets : ℕ) (side lead gap : ℝ), 0 ≤ lead ∧ 0 ≤ gap ∧ ∀ {R₁ : PacketRequest m n k b} {ι : Type}
      (A : ControlledPacketTests F b R₁ ι), jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) → ∀ step : ℝ, lead < step →
      ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ (P.working a).ordinary.larger →
        (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) → O.SlowAfter O.start →
        ∃ far : RateThreshold m, CommonFar A far ∧ ∃ (D : ℝ) (B : ControlledPacketTests F b (P.working a)
          (AnchoredPoint V.chart A O far gap ((P.working a).backstep + step))) (E : ∀ p, PacketEvaluation C (B.test p)),
          0 < D ∧ Nonempty (DifferentiatedPacketBounds B E) ∧ TrackedMembers V near growth B E ∧
          CommonFar B B.threshold ∧ RaysBounded B side depth D ∧ FrameReferences V.chart B ∧
          (∀ p, (B.test p).path.anchor = (A.test p.1.member).path.anchor ∧
            (B.test p).path.uncappedAnchor = freeMarks (A.test p.1.member).path ∧
            (∀ l, (B.test p).path.referenceLog (F.freeNode l) = (A.test p.1.member).path.referenceLog (F.freeNode l)) ∧
            (B.test p).path.start ≤ (A.test p.1.member).path.start) ∧
          (∀ late : RateThreshold m, CommonFar A late → ∃ late' : RateThreshold m, CommonFar A late' ∧
            ∀ p, late'.Ready (A.test p.1.member).path p.1.time → late.Ready (B.test p).path p.1.time) ∧
          (∀ p, (B.test p).path.domain = univ ∧ (B.test p).path.freeLog = (A.test p.1.member).path.freeLog ∧
            (B.test p).ordinary = O.test (P.working a).jetOrder p.1.member ∧
            p.1.lower ≤ (B.test p).geometry.commonStart ∧ (B.test p).geometry.commonStart < p.1.time ∧
            (B.test p).geometry.epsilon = (P.working a).maximumJoinEpsilon ∧ (B.test p).geometry.sidePower = V.power) ∧
          (∀ p (cut : ℝ), ExplicitPath (A.test p.1.member).path cut →
            cut ≤ (B.test p).workingAnchor - (P.working a).backstep →
            ExplicitPath (B.test p).path ((B.test p).workingAnchor - (P.working a).backstep)) ∧
          ∃ start : RateThreshold m, CommonFar A start ∧
            ∀ p : AnchoredPoint V.chart A O far gap ((P.working a).backstep + step),
              (A.test p.1.member).workingAnchor - R₁.backstep < p.1.lower →
              p.1.lower ≤ p.1.time - (P.working a).backstep - step →
              start.Ready (A.test p.1.member).path p.1.lower →
              start.Ready (A.test p.1.member).path (p.1.time - (P.working a).backstep) →
              (B.test p).geometry.commonStart = p.1.time - (P.working a).backstep := by
  obtain ⟨side₀, lead₀, jets₁, lead0, families⟩ := serve _ below
  obtain ⟨jets₂, tracked⟩ := exists_servedTrackedWith S (depth := depth) anchors P
  obtain ⟨side, lead, gap, lead0', gap0, rest⟩ := tracked a (jets₁ := jets₁) ⟨side₀, lead₀, lead0, families⟩ within
  exact ⟨max jets₂ (2 * jets₁ + 2), side, lead, gap, lead0', gap0, rest⟩

#print axioms exists_servedTrackedWith
#print axioms exists_servedTracked

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀}
  {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}

/-- The ray service constructs the selected admission. At a sample with
the additional clearance, the literal reading keeps the same input there. -/
theorem exists_servedReservedWith (S : RoomService V near) {depth : RayDepth V.chart}
    (anchors : PacketRegimeWitness C₀) (P : PreparedScalarAnswers V.carrier C growth) :
    ∃ jets₂ : ℕ, ∀ (a : P.Answer) {jets₁ : ℕ},
      ServesRoomsOwn V.chart V.mark V.order V.power near depth jets₁ (P.admission a) →
      (P.admission a).ordinary.larger ⊆ near →
      ∃ (side lead gap : ℝ), 0 ≤ lead ∧ 0 ≤ gap ∧ ∀ {R₁ : PacketRequest m n k b} {ι : Type}
        (A : ControlledPacketTests F b R₁ ι), max jets₂ (2 * jets₁ + 2) ≤ R₁.jetOrder →
        max jets₂ (2 * jets₁ + 2) ≤ R₁.taylorOrder →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) → ∀ step : ℝ, lead < step →
        ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ (P.admission a).ordinary.larger →
          (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) → O.SlowAfter O.start →
          ∃ far : RateThreshold m, CommonFar A far ∧ ∃ (D : ℝ)
            (B : ControlledPacketTests F b (P.admission a)
              (AnchoredPoint V.chart A O far gap ((P.admission a).backstep + step))),
            0 < D ∧ RaysBounded B side depth D ∧
            (∀ p, ((P.reading a B).test p).input (p.1.time : ℂ) = (B.test p).input (p.1.time : ℂ)) ∧
            (∀ p, (B.test p).geometry.commonStart + P.reserve a < p.1.time →
              ((P.reading a B).test p).geometry.commonStart < p.1.time) ∧
            ∃ E : ∀ p, PacketEvaluation C ((P.reading a B).test p),
              Nonempty (DifferentiatedPacketBounds (P.reading a B) E) ∧
              TrackedMembers V near growth (P.reading a B) E := by
  obtain ⟨jets, produce⟩ := exists_servedTrackedAdmissionWith S (depth := depth) anchors
  refine ⟨jets, fun a {jets₁} service within => ?_⟩
  obtain ⟨side, lead, gap, lead0, gap0, chooseTests⟩ := produce (P.admission a) service within
  refine ⟨side, lead, gap, lead0, gap0, fun A jet taylorOrder explicitA step leadStep O box compact fit range slow => ?_⟩
  obtain ⟨far, common, D, B, seed, positive, rays, angular, taylor, explicit, seedLifts, _, bounded,
    _, _, _, facts, rules, _⟩ := chooseTests A jet taylorOrder explicitA step leadStep O box compact fit range slow
  have rule (i) := rules i _ (explicitA i.1.member)
    ((i.1.cut.trans (facts i).2.2.2.1).trans_eq (B.test i).geometry_backstep)
  have power (i) := (facts i).2.2.2.2.2.2
  obtain ⟨E, bounds, tracked⟩ := TrackedRays.members_of_reserved P a rays rule explicit angular taylor
    V.room le_rfl power seed seedLifts
  refine ⟨far, common, D, B, positive, bounded, fun _ => rfl, fun p late => ?_, E, bounds, tracked⟩
  rw [(B.test p).geometry_backstep] at late
  change (B.test p).workingAnchor - ((P.working a).backstep + P.reserve a) + P.reserve a < p.1.time at late
  rw [((P.reading a B).test p).geometry_backstep]
  change (B.test p).workingAnchor - (P.working a).backstep < p.1.time
  linarith

#print axioms exists_servedReservedWith

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
