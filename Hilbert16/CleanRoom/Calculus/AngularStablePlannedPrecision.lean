import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMeasuredChartReply
import Hilbert16.CleanRoom.Calculus.AngularStableOverlayPrecision
import Hilbert16.CleanRoom.Calculus.StableChartLeaf
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.FramePolynomial.NumericalRestriction
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.RestrictRawRooms
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate.ColumnControls
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.RequestRooms.AngularRooms
/-! # The prescribed rates of planned stable replies

The flag evaluation supplies the same raw germs, lifts, and
chart backgrounds to the differentiated overlay estimates. The
request fixes the source precision before the reply family.
Source: 07-regular.tex:511–641; 03-separation.tex:91–112,149–204;
04-calculus.tex:90–158,455–489.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k}
  {b : Space n} {D : RealFlagCoordinates F n b}

set_option maxHeartbeats 1600000 in
/-- Planned stable bounds with both numerical rates on the exact reply. -/
theorem stable_plannedBounds_atLabels (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (P : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) (labels : Finset (Bool × PacketLabel m)) :
    ∃ precision : ℝ, 0 < precision ∧ ∀ Rq : PacketRequest m n k b,
    requestedMainLabels (stableRequestPlan X C hC P word Rq).working ⊆ labels → ∀ (O : PacketRequest m n k b)
    (hO : (stableRequestPlan X C hC P word Rq).working.Refines (O.withItems (stableRequestPlan X C hC P word Rq).working))
    {ι : Type} (A : ControlledPacketTests F b O ι)
    (rooms : ∀ i, ChartTestRooms (stableChartExtension P)
      ((A.withItems (stableRequestPlan X C hC P word Rq).working).test i))
    (flag : ∀ i, PacketFlagEvaluation (stableCore X C hC P word)
      ((A.withItems (stableRequestPlan X C hC P word Rq).working).test i)),
    ∃ (Ev : ∀ i, PacketEvaluation (stableCore X C hC P word)
        ((A.withItems (stableRequestPlan X C hC P word Rq).working).test i))
      (Db : DifferentiatedPacketBounds (A.withItems (stableRequestPlan X C hC P word Rq).working) Ev),
      Db.sourcePrecision = precision ∧ Db.joinPrecision = 1 ∧
      (∀ i, (Ev i).lift = (flag i).lift) ∧
      (∀ i, ChartFrameBackgroundEvaluation (stableChartExtension P) (flagChartRegular (stableChartExtension P)) (Ev i)) ∧
      (∀ t ht, (Db.transition t ht).truncation =
        sourcePrefixTruncation (stableCore X C hC P word).tree t.sign t.band t.prefixValues t.budget) ∧
      (∀ l sign j t ht matchAt, (Db.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation ((stableCore X C hC P word).backgroundAtlas l).tree sign j 0 t.budget) ∧
      (∀ src : PacketSourceIndex Db.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
      NumericalChartFrameCrossControl (A.withItems (stableRequestPlan X C hC P word Rq).working) Db ∧
      ∀ i u, (A.test i).path.start < u → Db.threshold.Ready (A.test i).path u →
        SafeColumn (Ev i) Db.threshold Db.constant u := by
  obtain ⟨precision, hprecision, readOverlay⟩ :=
    stable_overlayColumnBounds_atLabels X C hC P word labels
  refine ⟨precision, hprecision, ?_⟩
  intro Rq limited O hO ι A rooms flag
  let W := (stableRequestPlan X C hC P word Rq).working
  let Ow := O.withItems W
  let T := A.withItems W
  have main : ∀ T' : ControlledPacketTests F b Ow ι,
      T' = T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl →
      ∀ flag' : ∀ i, PacketFlagEvaluation (stableCore X C hC P word) (T'.test i),
      ∃ (Ev : ∀ i, PacketEvaluation (stableCore X C hC P word) (T'.test i))
        (Db : DifferentiatedPacketBounds T' Ev),
        Db.sourcePrecision = precision ∧ Db.joinPrecision = 1 ∧
        (∀ i, (Ev i).lift = (flag' i).lift) ∧
        (∀ i, ChartFrameBackgroundEvaluation (stableChartExtension P) (flagChartRegular (stableChartExtension P))
          (Ev i)) ∧
        (∀ t ht, (Db.transition t ht).truncation =
          sourcePrefixTruncation (stableCore X C hC P word).tree t.sign t.band t.prefixValues t.budget) ∧
        (∀ l sign j t ht matchAt, (Db.background_transition l sign j t ht matchAt).truncation =
          sourcePrefixTruncation ((stableCore X C hC P word).backgroundAtlas l).tree sign j 0 t.budget) ∧
        (∀ src : PacketSourceIndex Db.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
        NumericalChartFrameCrossControl T' Db ∧
        ∀ i u, (T'.test i).path.start < u → Db.threshold.Ready (T'.test i).path u →
          SafeColumn (Ev i) Db.threshold Db.constant u := by
    rintro T' rfl flag'
    let R₀ : PacketRequest m n k b := { Rq with
      taylorOrder := Ow.taylorOrder
      backstep := Ow.backstep
      backstep_positive := Ow.backstep_positive
      safeIntervalLength := Ow.safeIntervalLength
      safeIntervalLength_positive := Ow.safeIntervalLength_positive
      collarWindowConstant := Ow.collarWindowConstant
      collarWindowConstant_positive := Ow.collarWindowConstant_positive }
    let Q := (stableRequestPlan X C hC P word R₀).working
    have hOtaylor : 1 ≤ Ow.taylorOrder := by
      rcases hO with ⟨_, _, _, _, _, _, _, _, _, hTaylor, _, _, _⟩
      exact (stableRequestPlan_taylorOrder X C hC P word Rq).trans hTaylor
    have hQ : Q = { W with
        taylorOrder := Ow.taylorOrder
        backstep := Ow.backstep
        backstep_positive := Ow.backstep_positive
        safeIntervalLength := Ow.safeIntervalLength
        safeIntervalLength_positive := Ow.safeIntervalLength_positive
        collarWindowConstant := Ow.collarWindowConstant
        collarWindowConstant_positive := Ow.collarWindowConstant_positive } := by
      simpa only [max_eq_left hOtaylor] using stableRequestPlan_columnControls X C hC P word Rq Ow
    have hQP : Q.Refines (W.frameOverlay Ow) := by
      rw [hQ]
      rcases hO with ⟨_, hjoins, _, _, hside, heps, _, _, hjet, _, hback, hsmall, hlarge⟩
      exact ⟨Subset.rfl, hjoins, Subset.rfl, fun _ h => h, hside, heps,
        fun _ h => h, Subset.rfl, hjet, le_rfl, le_rfl, hsmall, hlarge⟩
    have htaylor : Q.taylorOrder = (W.frameOverlay Ow).taylorOrder := by rw [hQ]; rfl
    let T' := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
    let Tq := T'.weaken hQP htaylor
    have hlarge : Ow.ordinary.larger ⊆ W.ordinary.larger := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hroom : (W.frameOverlay Ow).ordinary.larger ⊆ (stableChartExtension P).domain :=
      fun _ hz => stableRequestPlan_chart X C hC P word Rq (hlarge hz)
    obtain ⟨H, expr, raw⟩ := stableJet_coverage X C hC P word R₀ Tq.commonBound
      (max Tq.bufferBound Tq.polylogBound) Tq.geometry_error
    have hc : ∀ i, ChartCovered (stableJet X C hC P word) (T'.test i) H :=
      fun i => RequestBoundsRestriction.chartRawCovered_unweaken (T'.test i) hQP
        (by rw [hQ]; rfl) (by rw [hQ]; rfl) (by rw [hQ]; rfl)
        (raw (Tq.test i).errorFromStart
          (RequestBoundsRestriction.chartRooms_weaken hQP
            (RequestBoundsRestriction.chartRooms_weaken (PacketRequest.frameOverlay_refines_right hO)
              (rooms i))) (Tq.geometry_bound i)
          ((Tq.buffer_bound i).trans (le_max_left _ _))
          ((Tq.polylog_bound i).trans (le_max_right _ _)) (Tq.errorFromStart_error_le i))
    obtain ⟨whole, lift, hwhole⟩ := exists_stableSeed_of_flag X C hC P word T' flag' H expr hc hroom
    choose seed hseedLift _terminal preserve hseedDom using
      fun i => (whole i).exists_raw_domains_in_retained_rooms_window
    have window : PacketFamilyCoverage T' seed := by
      obtain ⟨H₀, listed, cover⟩ := hwhole
      exact ⟨H₀, listed, fun i z time => preserve i z (cover i z time)⟩
    choose E' hE _terminal' using fun i => exists_chartReevaluation_with_terminalLift
      (stableJet X C hC P word) (stableMap_nodes_pos P) (T'.test i) (seed i)
      (fun _ _ => Set.Subset.rfl) (fun _ t => ⟨t, rfl⟩) (fun _ _ _ => rfl)
    have covers : T.Covers (stableRequestPlan X C hC P word Rq).comparisons := by
      intro e he
      change e ∈ ([] : List (RateExpression m)) at he
      simp at he
    obtain ⟨bounds, sourcePrecision, joinPrecision, hcross, hcut, hevery, truncations, backgrounds⟩ :=
      readOverlay Rq limited Ow hO ι T
      covers rooms seed E' hE window (by
        intro i sign α z hz
        rw [(hE i).domain] at hz
        obtain ⟨s, j, hj, hz⟩ := hseedDom i sign α z hz
        exact ⟨s, j, hj, (T.test i).weaken_domain_subset
          (PacketRequest.frameOverlay_refines_right hO) hz⟩)
    exact ⟨E', bounds, sourcePrecision, joinPrecision, fun i => (hE i).lift.trans ((hseedLift i).trans (lift i)),
      fun i => ⟨fun sign j z hz => ⟨((T'.test i).room_ordinary_range hz).1,
        hroom ((T'.test i).room_ordinary_range hz).2⟩,
        fun l sign α w z hz => (hE i).backgroundRaw_jet l sign α w z hz⟩,
      truncations, backgrounds, hcut, hcross, hevery⟩
  exact main T (T.weaken_self _).symm flag



/-- Specialize the common rate to the working labels of one request. -/
theorem stable_plannedBounds_with_precision (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (P : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) (Rq : PacketRequest m n k b) :
    ∃ precision : ℝ, 0 < precision ∧ ∀ (O : PacketRequest m n k b)
    (hO : (stableRequestPlan X C hC P word Rq).working.Refines (O.withItems (stableRequestPlan X C hC P word Rq).working))
    {ι : Type} (A : ControlledPacketTests F b O ι)
    (rooms : ∀ i, ChartTestRooms (stableChartExtension P)
      ((A.withItems (stableRequestPlan X C hC P word Rq).working).test i))
    (flag : ∀ i, PacketFlagEvaluation (stableCore X C hC P word)
      ((A.withItems (stableRequestPlan X C hC P word Rq).working).test i)),
    ∃ (Ev : ∀ i, PacketEvaluation (stableCore X C hC P word)
        ((A.withItems (stableRequestPlan X C hC P word Rq).working).test i))
      (Db : DifferentiatedPacketBounds (A.withItems (stableRequestPlan X C hC P word Rq).working) Ev),
      Db.sourcePrecision = precision ∧ Db.joinPrecision = 1 ∧
      (∀ i, (Ev i).lift = (flag i).lift) ∧
      (∀ i, ChartFrameBackgroundEvaluation (stableChartExtension P) (flagChartRegular (stableChartExtension P)) (Ev i)) ∧
      (∀ t ht, (Db.transition t ht).truncation =
        sourcePrefixTruncation (stableCore X C hC P word).tree t.sign t.band t.prefixValues t.budget) ∧
      (∀ l sign j t ht matchAt, (Db.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation ((stableCore X C hC P word).backgroundAtlas l).tree sign j 0 t.budget) ∧
      (∀ src : PacketSourceIndex Db.toUniformPacketBounds, src.term.mechanism.joinIndex = none) ∧
      NumericalChartFrameCrossControl (A.withItems (stableRequestPlan X C hC P word Rq).working) Db ∧
      ∀ i u, (A.test i).path.start < u → Db.threshold.Ready (A.test i).path u →
        SafeColumn (Ev i) Db.threshold Db.constant u := by
  obtain ⟨precision, positive, serve⟩ :=
    stable_plannedBounds_atLabels X C hC P word (requestedMainLabels (stableRequestPlan X C hC P word Rq).working)
  exact ⟨precision, positive, serve Rq Finset.Subset.rfl⟩

#print axioms stable_plannedBounds_atLabels

/-- Every stable chart with the exact stable core and plan pays its rates
on the selected reply, with the original safe-column condition. -/
theorem stable_chartBoundsAtPrecision (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (P : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    {V : Set (Space k)} (U : ChartFramePacket P word (stableChartExtension P) V)
    (hcore : U.core = stableCore X C hC P word) (hplan : HEq U.data.plan (stableRequestPlan X C hC P word))
    (Good : PacketRequest m n k b → (Bool → Fin m → FlagLift F) → Option (Fin m) → Set (Space (n + k)))
    (width : PacketRequest m n k b → ℝ) (Rq : PacketRequest m n k b) :
    ∃ precision : ℝ, 0 < precision ∧ PlannedChartBoundsAtPrecision U Good width Rq precision 1 := by
  obtain ⟨precision, hprecision, read⟩ := stable_plannedBounds_with_precision X C hC P word Rq
  have transport : ∀ (core : PacketCore (FlagLift F) F n b)
      (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R),
      core = stableCore X C hC P word → HEq plan (stableRequestPlan X C hC P word) →
      PlannedBoundsWithinAtPrecision (stableChartExtension P) U.regular core plan Good width Rq precision 1 := by
    rintro core plan rfl same
    obtain rfl := eq_of_heq same
    intro O refines ι A _ rooms seed
    obtain ⟨Ev, Db, rate, join, lift, frame, truncations, backgrounds, cutoffs, control, safe⟩ :=
      read O refines A rooms seed
    exact ⟨Ev, Db, rate, join, lift, frame, truncations, backgrounds, cutoffs, control,
      fun i u after ready _ =>
        safe i u (((A.test i).path_backstep.trans_eq (A.test i).geometry_backstep.symm).trans_lt after) ready⟩
  exact ⟨precision, hprecision, transport U.core U.data.plan hcore hplan⟩

#print axioms stable_plannedBounds_with_precision
#print axioms stable_chartBoundsAtPrecision

end Hilbert16.CleanRoom.JointGrowth
