import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularOwnReplyPrecision
import Hilbert16.CleanRoom.Calculus.ColumnLaw
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledListRuleReply
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleReply
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.WeightedCurves.CarriedSweepColumns
import Hilbert16.CleanRoom.WeightedCurves.SweptConsEstimates
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.CleanRoom.WeightedCurves.SweptLongReply
import Hilbert16.CleanRoom.WeightedCurves.SweptOwnPlans
import Hilbert16.RequestRooms.AngularRooms
/-! # The common measured reply of a primitive and the old occurrences -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.RateFamilyPreparation OwnPlanRequests

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {ι : Type}
  {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C}
  {g : PacketRequest m n k b → ℝ} {V : ServedChart C} (own : SweptOwnPlans V Z g) (S : ListAnswers V Y G)

open private sweepSetsAntitone from Hilbert16.CleanRoom.WeightedCurves.SweptLongReply

/-- At the given primitive request the same estimates pay the source
floor, the chosen truncations and the native short signed columns.
Source: `04-calculus.tex:34–77,95–127,223–241,407–432`. -/
def SweptOwnPlans.ReplyAtFloor (R : PacketRequest m n k b) (floor : ℝ) : Prop :=
  ∀ (O J : PacketRequest m n k b) (closed : ClosedDemands Z.core J),
    J = (own.plan R).lowerAngles O.maximumJoinEpsilon O.maximumJoinEpsilon_positive →
    LaterRequestExtension J (O.withItems J) → FitsAll Z.core O.ordinary J → closure O.ordinary.larger ⊆ own.box →
    ∀ {u : ℕ} {ι : Type} (A : ControlledPacketTests F b O ι), A.InAngularRooms → V.carrier.Carries A →
    CommonFar A A.threshold →
    ∀ seed : ∀ (e : Fin (u + 1)) i, PacketFlagEvaluation Z.core ((A.withItems J).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ, 0 < δ →
    ∃ (E : ∀ i, PacketEvaluation Z.core ((A.withItems J).test i))
      (D : DifferentiatedPacketBounds (A.withItems J) E),
      floor ≤ D.sourcePrecision ∧ (∀ e i, (E i).lift = (seed e i).lift) ∧
      (∀ e i c word z, z ∈ (E i).cutoffDomain c → z ∈ (seed e i).cutoffDomain c →
        ((E i).cutoff c).jet word z = ((seed e i).cutoff c).jet word z) ∧
      (∀ t ht, (D.transition t ht).truncation = (closed.cuts (O := O)).truncation t ht) ∧
      (∀ l sign j t ht matchAt, (D.background_transition l sign j t ht matchAt).truncation =
        (closed.cuts (O := O)).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ Q, Q.Refines (O.withItems J) → PacketLabelGrowth (A.withItems J) E Q (g Q)) ∧
      (∀ d ∈ D.threshold.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧
      (∀ src : PacketSourceIndex D.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
      NumericalChartFrameCrossControl (A.withItems J) D ∧
      ∀ i (x : ℝ), (A.test i).geometry.commonStart < x → D.threshold.Ready (A.test i).path x →
        GoodWindows (A.test i) O.collarWindowConstant
          (Icc (x - O.safeIntervalLength / 3) (x + O.safeIntervalLength / 3))
          (packetRealSourcePath (A.test i)) ((own.good R).sets δ) x →
        SafeColumn (E i) D.threshold D.constant x

private theorem sameRate (floor : ℝ) (q : Option (Fin v)) :
    ownOccurrenceRate (fun _ => floor) floor q = floor := by cases q <;> rfl

set_option maxHeartbeats 3200000 in
theorem OwnPlanRequests.measuredWithoutNew (own : OwnPlanRequests Z) (a : S.Answer) {N : ℕ}
    (pick : Fin (N + 1) → Option (Fin v)) (items : Fin (N + 1) → PacketRequest m n k b)
    (paid : ∀ e, Paid S a (items e) (pick e)) (_fitted : ∀ e, own.Fitted S a (pick e) (items e))
    (old : ∀ e, (pick e).isSome = true)
    (on : S.On a {x | ∃ e, pick e = some x})
    (A : ControlledPacketTests F b (S.working a).controls ι)
    (rates : CommonFar A A.threshold)
    (seed : ∀ e i, PacketFlagEvaluation (extendedList Y Z (pick e)).core ((A.withItems (items e)).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
    (cuts : ∀ e, WorkingCuts (extendedList Y Z (pick e)).core ((S.working a).controls.withItems (items e)))
    (chosen : ∀ e, Cuts (Z := Z) S a (items e) (pick e) (cuts e)) (δ : ℝ) (hδ : 0 < δ)
    {floor : ℝ} (source : S.ShortSourceFloor a floor)
    (angular : A.InAngularRooms) (carried : V.carrier.Carries A) :
    ∃ B : OwnEstimates (⟨(S.working a).controls, items⟩ : ListRequest m n k (N + 1) b) A
        (fun e => extendedList Y Z (pick e)),
      (∀ e, floor ≤ (B.bounds e).sourcePrecision) ∧
      ListReplyWithinAt (⟨(S.working a).controls, items⟩ : ListRequest m n k (N + 1) b) A (fun e => extendedList Y Z (pick e))
      cuts seed (fun e => extendedGrowth G g (pick e))
      (fun _ => (S.good a).sets δ) ((S.working a).controls.safeIntervalLength / 3) B := by
  have single (e : Fin (N + 1)) (x : Fin v) (h : pick e = some x) : S.On a {x} :=
    S.on_subset a {x | ∃ e, pick e = some x} {x} (singleton_subset_iff.mpr ⟨e, h⟩) on
  obtain ⟨x₀, B, rateB, liftB, cutoffB, truncB, backB, growthB, far, farRates, columnsB⟩ :=
    oldPartWithin_atPrecision S a pick items on A seed lifts (by
      cases h : pick 0 with
      | none => exact (by simpa [h] using old 0 : False).elim
      | some x => exact ⟨0, x, h⟩) (source := fun _ => floor) (join := fun _ => 0) δ ((S.working a).controls.safeIntervalLength / 3)
      (fun index on flags lifts => by
          obtain ⟨J, paidSource, read⟩ := source index on ι A angular carried flags lifts δ hδ
          exact ⟨J, fun e => ⟨paidSource e, (J.bounds e).joinPrecision_positive.le⟩, read⟩)
  choose M rateM liftM agreeM truncM backM using fun e => occurrence_atPrecision a
      (fun _ => floor) (fun _ => 0) floor 0 B x₀ (items 0) (pick e) (items e) (paid e)
    (single e) (fun h => (by simpa [h] using old e : False).elim) (seed e) (cuts e) (chosen e)
    (fun h => ⟨ListMember.own B (fun _ _ h => h) e (growthB e), rateB e, fun i => (liftB e i).trans (lifts 0 e i),
      cutoffB e h, fun on => ⟨truncB e on, backB e on⟩⟩)
    (fun h => (by simpa [h] using old e : False).elim)
  obtain ⟨Jout, precision, bounds⟩ :=
    replyOfMembersWithin_with_precision (W := ⟨(S.working a).controls, items⟩)
      (L := fun e => extendedList Y Z (pick e)) (cuts := cuts) (seed := seed)
      (G := fun e => extendedGrowth G g (pick e)) (Good := fun _ => (S.good a).sets δ)
      lifts B rates (width := (S.working a).controls.safeIntervalLength / 3) ⟨far, farRates, columnsB⟩ M liftM agreeM truncM backM
      (source := fun _ => floor) (join := fun _ => 0) (by
        intro e
        simpa only [sameRate] using rateM e)
  exact ⟨Jout, fun e => (precision e).1, bounds⟩

namespace SweptOwnPlans

set_option maxHeartbeats 3200000 in
/-- The selected weighted member and the old reply are read at a
common detuning and a column of the union of their own sweeps.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:46–77,95–127,223–241`. -/
theorem measuredLongReply (short : S.ShortWindows) (a : S.Answer) (R : PacketRequest m n k b)
    {floor : ℝ} (source : S.ShortSourceFloor a floor) (independent : own.ReplyAtFloor R floor) (c₀ : Fin v) {N : ℕ}
    (pick : Fin (N + 1) → Option (Fin v)) (items : Fin (N + 1) → PacketRequest m n k b)
    (paid : ∀ e, Paid S a (items e) (pick e)) (fitted : ∀ e, own.toOwnPlanRequests.Fitted S a (pick e) (items e))
    (atNew : ∃ e, pick e = none)
    (planned : ∀ e, pick e = none → items e =
      (own.plan R).lowerAngles (S.working a).controls.maximumJoinEpsilon
        (S.working a).controls.maximumJoinEpsilon_positive)
    (on : S.On a {x | ∃ e, pick e = some x})
    (A : ControlledPacketTests F b (S.working a).controls ι) (angular : A.InAngularRooms) (carried : V.carrier.Carries A)
    (rates : CommonFar A A.threshold)
    (seed : ∀ e i, PacketFlagEvaluation (extendedList Y Z (pick e)).core ((A.withItems (items e)).test i))
    (lifts : ∀ e e' i, (seed e i).lift = (seed e' i).lift)
    (cuts : ∀ e, WorkingCuts (extendedList Y Z (pick e)).core ((S.working a).controls.withItems (items e)))
    (chosen : ∀ e, Cuts (Z := Z) S a (items e) (pick e) (cuts e)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : OwnEstimates (⟨(S.working a).controls, items⟩ : ListRequest m n k (N + 1) b) A
        (fun e => extendedList Y Z (pick e)),
      (∀ e, floor ≤ (B.bounds e).sourcePrecision) ∧
      ListReplyWithinAt (⟨(S.working a).controls, items⟩ : ListRequest m n k (N + 1) b) A (fun e => extendedList Y Z (pick e))
      cuts seed (fun e => extendedGrowth G g (pick e))
      (fun _ => ((S.good a).append (own.good R)).sets δ) ((S.working a).controls.safeIntervalLength / 3) B := by
  classical
  have single (e : Fin (N + 1)) (x : Fin v) (h : pick e = some x) : S.On a {x} :=
    S.on_subset a {x | ∃ e, pick e = some x} {x} (singleton_subset_iff.mpr ⟨e, h⟩) on
  obtain ⟨eZ, atZ⟩ := atNew
  let J := items eZ
  have fitJ : own.toOwnPlanRequests.Fitted S a none J := by
    have h := fitted eZ
    rw [atZ] at h
    exact h
  let O := (S.working a).controls
  let sweeps := (S.good a).append (own.good R)
  have cut : closure O.ordinary.larger ⊆ sweeps.sweeps.near :=
    subset_inter (short.fits a) (fitJ.2.2.2.2.1.trans (own.good_fits R))
  have planJet : (own.plan R).jetOrder = J.jetOrder :=
    (congrArg PacketRequest.jetOrder (planned eZ atZ)).symm
  have planTaylor : (own.plan R).taylorOrder = J.taylorOrder :=
    (congrArg PacketRequest.taylorOrder (planned eZ atZ)).symm
  have controls := (refines_iff.mp fitJ.2.2.1.1).1
  have jet : sweeps.sweeps.order ≤ O.jetOrder := max_le (short.orders a).1
    (((own.good_orders R).1.trans_eq planJet).trans controls.jet)
  have taylor : sweeps.sweeps.order ≤ O.taylorOrder := max_le (short.orders a).2
    (((own.good_orders R).2.trans_eq planTaylor).trans controls.taylor)
  obtain ⟨δ₀, positive₀, selectColumn⟩ := V.sweptColumns A carried sweeps cut jet taylor
  let detune := min δ δ₀
  have positiveDetune : 0 < detune := lt_min hδ positive₀
  obtain ⟨H, numericalH, sweepColumn⟩ := selectColumn detune (min_le_right _ _)
  let E₀ (i : ι) : PacketFlagEvaluation Z.core ((A.withItems J).test i) := zedSeed (pick eZ) atZ (seed eZ i)
  let zseed (e : Fin (N + 1)) (i : ι) : PacketFlagEvaluation Z.core ((A.withItems J).test i) :=
    flagWithItems (S := items e) (zedFlag (pick e) (seed e i) (flagWithItems (S := J) (E₀ i)))
  have zlift (e : Fin (N + 1)) (i : ι) : (zseed e i).lift = (seed 0 i).lift :=
    zedFlag_lift (pick e) (seed e i) _ (lifts e 0 i) ((zedSeed_lift (pick eZ) atZ (seed eZ i)).trans (lifts eZ 0 i))
  obtain ⟨EZ, DZ, rateZ, liftZ, cutoffZ, truncZ, backZ, growthZ, namesZ, sourcesZ, controlZ, safeZ⟩ :=
    independent O J fitJ.1 (planned eZ atZ) fitJ.2.2.1 fitJ.2.2.2.1 fitJ.2.2.2.2.1
      A angular carried rates zseed (fun e e' i => (zlift e i).trans (zlift e' i).symm) detune positiveDetune
  have zedAgree (e : Fin (N + 1)) (h : pick e = none) (i : ι) :
      CutoffSeedAgreement (EZ i) (zedSeed (pick e) h (seed e i)) := by
    exact zedFlag_agree (pick e) h (seed e i) (flagWithItems (S := J) (E₀ i)) (EZ i) (cutoffZ e i)
  have zedLift (e : Fin (N + 1)) (i : ι) : (EZ i).lift = (seed e i).lift :=
    ((liftZ e i).trans (zlift e i)).trans (lifts 0 e i)
  have commonZ : CommonFar A DZ.threshold := fun d hd => by
    obtain ⟨t, ht, same⟩ := namesZ d hd
    exact same ▸ rates t ht
  by_cases old : ∃ e x, pick e = some x
  · obtain ⟨x₀, B, rateB, liftB, cutoffB, truncB, backB, growthB, far, farRates, columnsB⟩ :=
      oldPartWithin_atPrecision S a pick items on A seed lifts old (source := fun _ => floor) (join := fun _ => 0) detune (O.safeIntervalLength / 3)
        (fun index on flags lifts => by
          obtain ⟨J, paidSource, read⟩ := source index on ι A angular carried flags lifts detune positiveDetune
          exact ⟨J, fun e => ⟨paidSource e, (J.bounds e).joinPrecision_positive.le⟩, read⟩)
    let B' := B.consSwept (V := V) DZ rates namesZ sourcesZ controlZ angular (S.good a) (own.good R)
      detune far H farRates numericalH sweepColumn columnsB safeZ
    have columns : ∃ far' : RateThreshold m, CommonFar A far' ∧ ∀ p i (u : ℝ), (A.test i).geometry.commonStart < u →
        ForwardTarget A far' i u → GoodWindows (A.test i) (S.working a).controls.collarWindowConstant
          (Icc (u - O.safeIntervalLength / 3) (u + O.safeIntervalLength / 3))
          (packetRealSourcePath (A.test i)) (sweeps.sets δ) u →
        SafeColumn (B'.evaluation p i) (B'.bounds p).threshold (B'.bounds p).constant u := by
      refine ⟨⟨DZ.threshold.comparisons ++ far.comparisons⟩, commonZ.append farRates, fun p i u after target good => ?_⟩
      have second : ForwardTarget A far i u :=
        ⟨target.1, target.2.1, fun d hd => target.2.2 d (List.mem_append_right _ hd)⟩
      refine Fin.cases ?_ (fun y => ?_) p
      · exact safeZ i u after (fun d hd => target.2.2 d (List.mem_append_left _ hd))
          (good.mono fun j => (sweepSetsAntitone sweeps (min_le_left _ _) j).trans (by
            change ((S.good a).append (own.good R)).sets detune j ⊆ _
            rw [GoodSweeps.sets_append]; exact inter_subset_right))
      · exact columnsB y i u after second (good.mono fun j =>
          (sweepSetsAntitone sweeps (min_le_left _ _) j).trans (by
            change ((S.good a).append (own.good R)).sets detune j ⊆ _
            rw [GoodSweeps.sets_append]; exact inter_subset_left))
    choose M rateM liftM agreeM truncM backM using fun e => occurrence_atPrecision a
      (fun _ => floor) (fun _ => 0) floor 0 B' x₀ J (pick e) (items e) (paid e) (single e)
      (fun h => (planned e h).trans (planned eZ atZ).symm) (seed e) (cuts e) (chosen e)
      (fun h => ⟨ListMember.own B' (fun _ _ h => h) e.succ (growthB e), rateB e, fun i => (liftB e i).trans (lifts 0 e i),
        cutoffB e h, fun on => ⟨truncB e on, backB e on⟩⟩)
      (fun h => ⟨ListMember.own B' (fun _ _ h => h) 0 growthZ, ⟨rateZ, DZ.joinPrecision_positive.le⟩, zedLift e, zedAgree e h,
        fun _ => ⟨truncZ, backZ⟩⟩)
    obtain ⟨Jout, precision, bounds⟩ :=
      replyOfMembersWithin_with_precision (W := ⟨(S.working a).controls, items⟩)
        (L := fun e => extendedList Y Z (pick e)) (cuts := cuts) (seed := seed)
        (G := fun e => extendedGrowth G g (pick e)) (Good := fun _ => sweeps.sets δ)
        lifts B' rates (width := (S.working a).controls.safeIntervalLength / 3) columns M liftM agreeM truncM backM
        (source := fun _ => floor) (join := fun _ => 0) (by
          intro e
          simpa only [sameRate] using rateM e)
    exact ⟨Jout, fun e => (precision e).1, bounds⟩
  · have allZ (e : Fin (N + 1)) : pick e = none := by
      rcases h : pick e with _ | x
      · rfl
      · exact (old ⟨e, x, h⟩).elim
    let B₀ : OwnEstimates (⟨(S.working a).controls, Fin.elim0⟩ : ListRequest m n k 0 b) A
        (Fin.elim0 : Fin 0 → FrameAtom C) :=
      OwnEstimates.empty (C := C) (⟨(S.working a).controls, Fin.elim0⟩ : ListRequest m n k 0 b) A
        (Fin.elim0 : Fin 0 → FrameAtom C)
    let B' := B₀.consSwept (V := V) DZ rates namesZ sourcesZ controlZ angular (S.good a) (own.good R)
      detune ⟨[]⟩ H (fun _ hx => (List.not_mem_nil hx).elim) numericalH sweepColumn (fun e => e.elim0) safeZ
    have columns : ∃ far' : RateThreshold m, CommonFar A far' ∧ ∀ p i (u : ℝ), (A.test i).geometry.commonStart < u →
        ForwardTarget A far' i u → GoodWindows (A.test i) (S.working a).controls.collarWindowConstant
          (Icc (u - O.safeIntervalLength / 3) (u + O.safeIntervalLength / 3))
          (packetRealSourcePath (A.test i)) (sweeps.sets δ) u →
        SafeColumn (B'.evaluation p i) (B'.bounds p).threshold (B'.bounds p).constant u := by
      refine ⟨DZ.threshold, commonZ, fun p i u after target windows => ?_⟩
      refine Fin.cases ?_ (fun y => y.elim0) p
      exact safeZ i u after target.2.2 (windows.mono fun j => (sweepSetsAntitone sweeps (min_le_left _ _) j).trans (by
          change ((S.good a).append (own.good R)).sets detune j ⊆ _
          rw [GoodSweeps.sets_append]; exact inter_subset_right))
    choose M rateM liftM agreeM truncM backM using fun e => occurrence_atPrecision a
      (fun _ => floor) (fun _ => 0) floor 0 B' c₀ J (pick e) (items e) (paid e) (single e)
      (fun h => (planned e h).trans (planned eZ atZ).symm) (seed e) (cuts e) (chosen e)
      (fun h => absurd h (by rw [allZ e]; simp))
      (fun h => ⟨ListMember.own B' (fun _ _ h => h) 0 growthZ, ⟨rateZ, DZ.joinPrecision_positive.le⟩, zedLift e, zedAgree e h,
        fun _ => ⟨truncZ, backZ⟩⟩)
    obtain ⟨Jout, precision, bounds⟩ :=
      replyOfMembersWithin_with_precision (W := ⟨(S.working a).controls, items⟩)
        (L := fun e => extendedList Y Z (pick e)) (cuts := cuts) (seed := seed)
        (G := fun e => extendedGrowth G g (pick e)) (Good := fun _ => sweeps.sets δ)
        lifts B' rates (width := (S.working a).controls.safeIntervalLength / 3) columns M liftM agreeM truncM backM
        (source := fun _ => floor) (join := fun _ => 0) (by
          intro e
          simpa only [sameRate] using rateM e)
    exact ⟨Jout, fun e => (precision e).1, bounds⟩

end SweptOwnPlans

#print axioms OwnPlanRequests.measuredWithoutNew
#print axioms SweptOwnPlans.measuredLongReply

end Hilbert16.CleanRoom.JointGrowth
