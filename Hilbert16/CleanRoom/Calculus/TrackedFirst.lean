import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.PreparedColumnRateLower
import Hilbert16.CleanRoom.Calculus.PreparedEntireFreePath
import Hilbert16.CleanRoom.Calculus.PreparedNativeReferenceFloors
import Hilbert16.CleanRoom.Calculus.RayAgreement
import Hilbert16.CleanRoom.Calculus.ReadyRay
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The first tracked tests over explicit free paths

A family over explicit free paths with any real backgrounds is served at a request on new path objects: they have the free
logarithms, the anchors, the marks and the starts of the given paths, their domain is the whole plane, and their real
backgrounds are those of the chart after the starts of the rooms. The numerical comparisons at every later column of
the new paths are paid by those of the given paths.
Source: `02-flags.tex:288–407,581–697`; `03-separation.tex:78–112`; `04-calculus.tex:34–77,223–241,663–694,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {R₁ : PacketRequest m n₁ k b₁} {W : PacketRequest m n k b}
  {ι : Type} {V : ServedChart C} {near : Set (ComplexSpace n)}

/-- The new path object of a member. It has the free logarithms, the marks and the start of the member, and the given
background. Source: `02-flags.tex:288–364,389–392`. -/
def firstPath (P : FreePath F) (rules : FollowsFreeRules P) (background : ℝ → Space m)
    (smooth : ContDiff ℝ (⊤ : ℕ∞) background) : FreePath F :=
  FreePath.withReferenceBackground (FreePath.entireContinuation P rules) background smooth

theorem firstPath_real (P : FreePath F) (rules : FollowsFreeRules P) (background : ℝ → Space m)
    (smooth : ContDiff ℝ (⊤ : ℕ∞) background) (l : Fin k) :
    (firstPath P rules background smooth).referenceLog (F.freeNode l) = P.referenceLog (F.freeNode l) :=
  FreePath.withReferenceBackground_log_eq (FreePath.entireContinuation P rules) background smooth (mem_range_self l)

set_option maxHeartbeats 1000000 in
/-- The first tracked tests over the explicit free paths of a given family, at every backstep at least that of the
request, with one gap of the histories fixed with the request before its backstep and before the family.
Source: `02-flags.tex:288–407,581–697`; `03-separation.tex:78–112`; `04-calculus.tex:34–77,223–241,663–694,795–855`. -/
theorem exists_firstTrackedLed_of_service (neighbourhood : RealNeighbourhood V.chart near)
    (backgrounds : SlowBackgroundsIn V.chart near V.order) (anchors : PacketRegimeWitness C₀)
    (W : PacketRequest m n k b) {jets : ℕ}
    (service : ServesStartsLed V.chart V.mark V.order V.power near jets W) :
    ∃ gap : ℝ, 0 ≤ gap ∧ ∀ (back : ℝ) (longer : W.backstep ≤ back) {n₁ : ℕ} {b₁ : Space n₁}
      {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι), R₁.backstep < back →
    (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
    ∀ (O : StripTests n b ι) {box : Set (ComplexSpace n)}, IsCompact box → box ⊆ near →
    box ⊆ W.ordinary.larger → (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) → O.SlowAfter O.start →
    ∃ far : RateThreshold m, CommonFar A far ∧ ∀ {κ : Type} (index : κ → ι) (lower time : κ → ℝ),
      (∀ a, (A.test (index a)).workingAnchor - R₁.backstep < lower a - gap) → (∀ a, lower a < time a) →
      (∀ a, O.start (index a) ≤ lower a - gap) → (∀ a, FreeRay V.chart (A.test (index a)).path (lower a - gap)) →
      (∀ a, far.Ready (A.test (index a)).path (lower a - gap)) → (∀ a, far.Ready (A.test (index a)).path (time a)) →
      ∃ (B : ControlledPacketTests F b (W.withBackstep back longer) κ) (E : ∀ a, PacketFlagEvaluation C (B.test a)),
        Tracked V near B (O.reindex index) box ∧ B.InAngularRooms ∧
          Nonempty (OrdinaryTaylorControl B W.taylorOrder) ∧ CommonFar B B.threshold ∧
          (∀ a, (B.test a).path.freeLog = (A.test (index a)).path.freeLog ∧
            (B.test a).path.anchor = (A.test (index a)).path.anchor ∧
            (B.test a).path.start = (A.test (index a)).path.start ∧
            (∀ l, (B.test a).path.referenceLog (F.freeNode l) = (A.test (index a)).path.referenceLog (F.freeNode l)) ∧
            lower a ≤ (B.test a).geometry.commonStart ∧ (B.test a).geometry.commonStart < time a ∧
            (B.test a).geometry.epsilon = W.maximumJoinEpsilon ∧ (B.test a).geometry.sidePower = V.power ∧
            (E a).lift = V.mark (B.test a).path.freeLog ∧
            ∀ sign (t : ℝ), (B.test a).geometry.commonStart < t →
              (E a).lift sign V.chart.firstBand = V.chart.realLift (packetRealSourcePath (B.test a) t)) ∧
          ∀ late : RateThreshold m, CommonFar B late → ∃ late' : RateThreshold m, CommonFar A late' ∧
            ∀ a u, (B.test a).geometry.commonStart < u → far.Ready (A.test (index a)).path u →
              late'.Ready (A.test (index a)).path u → late.Ready (B.test a).path u := by
  obtain ⟨gap, gap0, rays⟩ := roomRays_of_explicitLed neighbourhood service backgrounds V.room anchors
  refine ⟨gap, gap0, fun back longer {n₁} {b₁} {R₁} {ι} A shorter explicit O {box} compact inside within range slow => ?_⟩
  obtain ⟨far₀, common₀, ⟨Y⟩⟩ := rays back longer A shorter explicit O box compact inside within range slow
  -- a threshold ready at the start of a history makes the served one ready from there on
  obtain ⟨H, commonH, rayReady⟩ := CommonFar.exists_readyRay A common₀
  refine ⟨⟨far₀.comparisons ++ H.comparisons⟩, common₀.append commonH,
    fun {κ} index lower time early before started ray readyEarly ready => ?_⟩
  have use {P : FreePath F} {u : ℝ} (h : RateThreshold.Ready ⟨far₀.comparisons ++ H.comparisons⟩ P u) : far₀.Ready P u :=
    fun e he => h e (List.mem_append_left _ he)
  have cut (a : κ) : (A.test (index a)).workingAnchor - R₁.backstep ≤ lower a := by linarith [early a]
  let point (a : κ) : RealPoint V.chart A O far₀ gap := RealPoint.ofEarly gap0 (index a) (time a) (lower a) (before a)
    (early a) (started a) (ray a) (use (readyEarly a)) (use (ready a))
  let U (a : κ) := Y.actual.test (point a)
  let Q (a : κ) : FreePath F := firstPath (A.test (index a)).path (explicit (index a)).tuned.follows
    (U a).path.referenceBackground (U a).path.referenceBackground_smooth
  have starts (a : κ) : lower a ≤ (U a).geometry.commonStart := Y.started (point a)
  have startQ (a : κ) : (Q a).start ≤ (U a).geometry.commonStart :=
    ((A.test (index a)).path_backstep.trans (cut a)).trans (starts a)
  have realQ (a : κ) (l : Fin k) : (Q a).referenceLog (F.freeNode l) = (A.test (index a)).path.referenceLog (F.freeNode l) :=
    firstPath_real _ _ _ _ l
  have marks (p : RealPoint V.chart A O far₀ gap) : (Y.actual.test p).path.uncappedAnchor = (A.test p.member).path.uncappedAnchor :=
    (Y.marks p).trans (explicit p.member).free_marks
  have agrees (a : κ) : AgreesAfter (U a).path (Q a) (U a).geometry.commonStart :=
    AgreesAfter.of_backgrounds (Y.free_log (point a)).symm (Y.anchor (point a)).symm (marks (point a)).symm
      (fun l => (realQ a l).trans (Y.free_reference (point a) l).symm) (fun _ _ => rfl) (U a).geometry.path_start (startQ a)
  obtain ⟨B, E, tracked, angular, taylor, rates, data⟩ := Y.exists_tracked compact inside range slow point Q agrees startQ
    (fun _ => rfl) fun a => ((explicit (index a)).of_same (Q := Q a) rfl rfl rfl le_rfl
      (A.test (index a)).path_backstep).mono ((cut a).trans (starts a))
  have source (p : RealPoint V.chart A O far₀ gap) (t : ℝ) : packetRealSourcePath (Y.actual.test p) t =
      freePathInput (A.test p.member).path (O.reference p.member) t := by
    unfold packetRealSourcePath freePathInput
    rw [Y.ordinary p, O.test_reference, Y.free_log p]
  have sourceB (a : κ) (t : ℝ) : packetRealSourcePath (B.test a) t =
      freePathInput (A.test (index a)).path (O.reference (index a)) t := by
    rw [tracked.source, (data a).1]
    rfl
  refine ⟨B, E, tracked, angular, taylor, rates, fun a => ?_, fun late commonLate => ?_⟩
  · obtain ⟨path, start, joins, power, lift⟩ := data a
    refine ⟨by rw [path]; rfl, by rw [path]; rfl, by rw [path]; rfl, fun l => by rw [path]; exact realQ a l, ?_, ?_, joins,
      power, ?_, fun sign t late => ?_⟩
    · rw [start]
      exact starts a
    · rw [start]
      exact Y.before (point a)
    · rw [lift, Y.lifts (point a), path]
      rfl
    · rw [lift, sourceB a t, ← source (point a) t]
      refine Y.real_lift (point a) sign t ?_
      rw [start, (U a).geometry_backstep] at late
      exact late
  · obtain ⟨late', commonLate', pays⟩ := Y.levels late commonLate
    refine ⟨late', commonLate', fun a u past base paid => ?_⟩
    rw [(data a).2.1] at past
    have later := starts a
    let here : RealPoint V.chart A O far₀ gap := RealPoint.ofEarly gap0 (index a) u (U a).geometry.commonStart past
      (by linarith [early a]) (by linarith [started a]) (fun t beyond => ray a t (by linarith))
      (rayReady (index a) (lower a - gap) (early a) (fun e he => readyEarly a e (List.mem_append_right _ he)) _
        (by linarith))
      (use base)
    let P := (Y.actual.test here).path
    have hereStart : (Y.actual.test here).geometry.commonStart < u := Y.before here
    have same : AgreesAfter P (Q a) (Y.actual.test here).geometry.commonStart := by
      refine AgreesAfter.of_backgrounds (Y.free_log here).symm (Y.anchor here).symm (marks here).symm
        (fun l => (realQ a l).trans (Y.free_reference here l).symm) (fun v beyond => ?_)
        (Y.actual.test here).geometry.path_start ((startQ a).trans (Y.started here))
      have new := (Y.references here v ((Y.actual.test here).geometry_backstep ▸ beyond)).2
      have old := (Y.references (point a) v ((U a).geometry_backstep ▸ (Y.started here).trans_lt beyond)).2
      change (U a).path.referenceBackground v = P.referenceBackground v
      rw [old, new, source, source]
    rw [(data a).1]
    exact (same.ready hereStart late).mpr (pays here paid)

/-- The first tracked tests over the explicit free paths of a given family, at every backstep at least that of the
request, with one gap of the histories fixed with the request before its backstep and before the family.
Source: `02-flags.tex:288–407,581–697`; `03-separation.tex:78–112`; `04-calculus.tex:34–77,223–241,663–694,795–855`. -/
theorem exists_firstTrackedLed (S : RoomService V near) (anchors : PacketRegimeWitness C₀)
    (W : PacketRequest m n k b) (bound : ℕ) (jet : W.jetOrder ≤ bound) (taylor : W.taylorOrder ≤ bound)
    (below : ∀ j, W.maximumJoinEpsilon j ≤ S.ceiling bound j) :
    ∃ gap : ℝ, 0 ≤ gap ∧ ∀ (back : ℝ) (longer : W.backstep ≤ back) {n₁ : ℕ} {b₁ : Space n₁}
      {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι), R₁.backstep < back →
    (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
    ∀ (O : StripTests n b ι) {box : Set (ComplexSpace n)}, IsCompact box → box ⊆ near →
    box ⊆ W.ordinary.larger → (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) → O.SlowAfter O.start →
    ∃ far : RateThreshold m, CommonFar A far ∧ ∀ {κ : Type} (index : κ → ι) (lower time : κ → ℝ),
      (∀ a, (A.test (index a)).workingAnchor - R₁.backstep < lower a - gap) → (∀ a, lower a < time a) →
      (∀ a, O.start (index a) ≤ lower a - gap) → (∀ a, FreeRay V.chart (A.test (index a)).path (lower a - gap)) →
      (∀ a, far.Ready (A.test (index a)).path (lower a - gap)) → (∀ a, far.Ready (A.test (index a)).path (time a)) →
      ∃ (B : ControlledPacketTests F b (W.withBackstep back longer) κ) (E : ∀ a, PacketFlagEvaluation C (B.test a)),
        Tracked V near B (O.reindex index) box ∧ B.InAngularRooms ∧
          Nonempty (OrdinaryTaylorControl B W.taylorOrder) ∧ CommonFar B B.threshold ∧
          (∀ a, (B.test a).path.freeLog = (A.test (index a)).path.freeLog ∧
            (B.test a).path.anchor = (A.test (index a)).path.anchor ∧
            (B.test a).path.start = (A.test (index a)).path.start ∧
            (∀ l, (B.test a).path.referenceLog (F.freeNode l) = (A.test (index a)).path.referenceLog (F.freeNode l)) ∧
            lower a ≤ (B.test a).geometry.commonStart ∧ (B.test a).geometry.commonStart < time a ∧
            (B.test a).geometry.epsilon = W.maximumJoinEpsilon ∧ (B.test a).geometry.sidePower = V.power ∧
            (E a).lift = V.mark (B.test a).path.freeLog ∧
            ∀ sign (t : ℝ), (B.test a).geometry.commonStart < t →
              (E a).lift sign V.chart.firstBand = V.chart.realLift (packetRealSourcePath (B.test a) t)) ∧
          ∀ late : RateThreshold m, CommonFar B late → ∃ late' : RateThreshold m, CommonFar A late' ∧
            ∀ a u, (B.test a).geometry.commonStart < u → far.Ready (A.test (index a)).path u →
              late'.Ready (A.test (index a)).path u → late.Ready (B.test a).path u :=
  exists_firstTrackedLed_of_service (V := V) S.neighbourhood (S.slow V.order) anchors W
    (S.servesStartsLed bound W jet taylor below)

/-- The first tracked tests over the explicit free paths of a given family, at the backstep of the request.
Source: `02-flags.tex:288–407,581–697`; `03-separation.tex:78–112`; `04-calculus.tex:34–77,223–241,663–694,795–855`. -/
theorem exists_firstTracked (S : RoomService V near) (anchors : PacketRegimeWitness C₀)
    (A : ControlledPacketTests F b₁ R₁ ι) (shorter : R₁.backstep < W.backstep)
    (explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep))
    (O : StripTests n b ι) {box : Set (ComplexSpace n)} (compact : IsCompact box) (inside : box ⊆ near)
    (within : box ⊆ W.ordinary.larger) (range : ∀ i, MapsTo (O.value i) (interpolationStrip O.width) box)
    (slow : O.SlowAfter O.start)
    (bound : ℕ) (jet : W.jetOrder ≤ bound) (taylor : W.taylorOrder ≤ bound)
    (below : ∀ j, W.maximumJoinEpsilon j ≤ S.ceiling bound j) :
    ∃ (gap : ℝ) (far : RateThreshold m), 0 ≤ gap ∧ CommonFar A far ∧ ∀ {κ : Type} (index : κ → ι) (lower time : κ → ℝ),
      (∀ a, (A.test (index a)).workingAnchor - R₁.backstep < lower a - gap) → (∀ a, lower a < time a) →
      (∀ a, O.start (index a) ≤ lower a - gap) → (∀ a, FreeRay V.chart (A.test (index a)).path (lower a - gap)) →
      (∀ a, far.Ready (A.test (index a)).path (lower a - gap)) → (∀ a, far.Ready (A.test (index a)).path (time a)) →
      ∃ (B : ControlledPacketTests F b W κ) (E : ∀ a, PacketFlagEvaluation C (B.test a)),
        Tracked V near B (O.reindex index) box ∧ B.InAngularRooms ∧ Nonempty (OrdinaryTaylorControl B W.taylorOrder) ∧
          CommonFar B B.threshold ∧
          (∀ a, (B.test a).path.freeLog = (A.test (index a)).path.freeLog ∧
            (B.test a).path.anchor = (A.test (index a)).path.anchor ∧
            (B.test a).path.start = (A.test (index a)).path.start ∧
            (∀ l, (B.test a).path.referenceLog (F.freeNode l) = (A.test (index a)).path.referenceLog (F.freeNode l)) ∧
            lower a ≤ (B.test a).geometry.commonStart ∧ (B.test a).geometry.commonStart < time a ∧
            (B.test a).geometry.epsilon = W.maximumJoinEpsilon ∧ (B.test a).geometry.sidePower = V.power ∧
            (E a).lift = V.mark (B.test a).path.freeLog ∧
            ∀ sign (t : ℝ), (B.test a).geometry.commonStart < t →
              (E a).lift sign V.chart.firstBand = V.chart.realLift (packetRealSourcePath (B.test a) t)) ∧
          ∀ late : RateThreshold m, CommonFar B late → ∃ late' : RateThreshold m, CommonFar A late' ∧
            ∀ a u, (B.test a).geometry.commonStart < u → far.Ready (A.test (index a)).path u →
              late'.Ready (A.test (index a)).path u → late.Ready (B.test a).path u := by
  obtain ⟨gap, gap0, tracked⟩ := exists_firstTrackedLed S anchors W bound jet taylor below
  obtain ⟨far, common, rest⟩ := tracked W.backstep le_rfl A shorter explicit O compact inside within range slow
  rw [withBackstep_own] at rest
  exact ⟨gap, far, gap0, common, rest⟩

/-- On every path over a member of an explicit family whose backgrounds are those of the chart, the logarithms are at most
twice their speeds beyond a common threshold.
Source: `02-flags.tex:366–387,409–505`; `03-separation.tex:1335–1374`; `04-calculus.tex:46–77,663–694`. -/
theorem exists_firstRates_of_slow (slowBackgrounds : SlowBackgroundsIn V.chart near 1)
    (anchors : PacketRegimeWitness C₀) :
    ∃ jets : ℕ, ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
      jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
      ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near →
        (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) →
        O.SlowAfter O.start →
        ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i (lower t : ℝ) (Q : FreePath F), lower < t →
          (A.test i).workingAnchor - R₁.backstep ≤ lower → O.start i ≤ lower → FreeRay V.chart (A.test i).path lower →
          H.Ready (A.test i).path t → Q.freeLog = (A.test i).path.freeLog → Q.start = (A.test i).path.start →
          (∀ u, lower < u → Q.referenceBackground u =
            V.chart.realBackgroundFunction (freePathInput (A.test i).path (O.reference i) u)) →
          ∀ j, Q.referenceLog j t ≤ 2 * Q.rate j t := by
  obtain ⟨jets, slowly⟩ := slowBackgrounds
  refine ⟨jets, fun A jet taylor tuned O box compact inside range slow => ?_⟩
  obtain ⟨M, H₁, positive, common₁, small⟩ := slowly A jet taylor tuned O box compact inside range slow
  obtain ⟨H₂, common₂, rates⟩ := controlledFamily_preparedRateLower anchors A positive
  refine ⟨⟨H₁.comparisons ++ H₂.comparisons⟩, common₁.append common₂,
    fun i lower t Q past cut started ray ready free start background j => ?_⟩
  obtain ⟨ready₁, ready₂⟩ := (RateThreshold.ready_append H₁ H₂).mp ready
  have germ (l : Fin m) : (fun u => Q.referenceBackground u l) =ᶠ[𝓝 t] fun u =>
      V.chart.realBackgroundFunction (freePathInput (A.test i).path (O.reference i) u) l := by
    filter_upwards [Ioi_mem_nhds past] with u hu
    rw [background u hu]
  have bound (l : Fin m) : |Q.referenceBackground t l| ≤ M ∧ |deriv (fun u => Q.referenceBackground u l) t| ≤ M := by
    refine ⟨?_, ?_⟩
    · have h := small i lower t past cut started ray ready₁ l 0 zero_le_one
      rw [iteratedDeriv_zero] at h
      rw [background t past]
      exact h
    · have h := small i lower t past cut started ray ready₁ l 1 le_rfl
      rw [iteratedDeriv_one] at h
      rw [(germ l).deriv_eq]
      exact h
  have base : (A.test i).path.start < t := ((A.test i).path_backstep.trans cut).trans_lt past
  have h := rates i t (cut.trans_lt past) ready₂ Q.referenceBackground Q.referenceBackground_smooth bound j
  let P := FreePath.withReferenceBackground (A.test i).path Q.referenceBackground Q.referenceBackground_smooth
  have logs : Q.referenceLog j =ᶠ[𝓝 t] P.referenceLog j := by
    filter_upwards [Ioi_mem_nhds base] with u hu
    exact FreePath.referenceLog_eq_of_commonRay Q P free rfl (start ▸ hu) hu j
  have rate : Q.rate j t = P.rate j t := logs.deriv_eq
  rw [logs.eq_of_nhds, rate]
  change P.referenceLog j t / 2 ≤ P.rate j t at h
  linarith

/-- On every path over a member of an explicit family whose backgrounds are those of the chart, the logarithms are at most
twice their speeds beyond a common threshold.
Source: `02-flags.tex:366–387,409–505`; `03-separation.tex:1335–1374`; `04-calculus.tex:46–77,663–694`. -/
theorem exists_firstRates (S : RoomService V near) (anchors : PacketRegimeWitness C₀) :
    ∃ jets : ℕ, ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
      jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
      ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near →
        (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) →
        O.SlowAfter O.start →
        ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i (lower t : ℝ) (Q : FreePath F), lower < t →
          (A.test i).workingAnchor - R₁.backstep ≤ lower → O.start i ≤ lower → FreeRay V.chart (A.test i).path lower →
          H.Ready (A.test i).path t → Q.freeLog = (A.test i).path.freeLog → Q.start = (A.test i).path.start →
          (∀ u, lower < u → Q.referenceBackground u =
            V.chart.realBackgroundFunction (freePathInput (A.test i).path (O.reference i) u)) →
          ∀ j, Q.referenceLog j t ≤ 2 * Q.rate j t :=
  exists_firstRates_of_slow (V := V) (S.slow 1) anchors

#print axioms exists_firstTrackedLed_of_service
#print axioms exists_firstRates_of_slow
#print axioms exists_firstTrackedLed
#print axioms exists_firstTracked
#print axioms exists_firstRates

end Hilbert16.CleanRoom.JointGrowth
