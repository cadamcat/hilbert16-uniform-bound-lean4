import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.NumericalRestriction
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.RestrictRawRooms
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Growth
import Hilbert16.MixedLayers.Weighted.Pending.ControlledCoverage
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound
import Hilbert16.MixedLayers.Weighted.Pending.FamilyCoverageOfControls
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.DetunedSafeColumn
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PlanControls
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PoleSweeps
import Hilbert16.MixedLayers.Weighted.Pending.PlannedRawBounds
import Hilbert16.MixedLayers.Weighted.Pending.RawDomainRetag
import Hilbert16.MixedLayers.Weighted.Pending.Sources
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.Transitions
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.RawBoundsTransport
import Hilbert16.OneRateLayers.Pending.RawBoundsPlanned
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.OneRateLayers.PlanRoom
/-!
# Overlay re-evaluations and detuned differentiated bounds for weighted charts

Source: `08-mixed.tex:1138–1225,1279–1306`; `03-separation.tex:91–112,149–205`;
`04-calculus.tex:90–158`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Restrict raw domains to retained rooms and re-evaluate background packets and auxiliary
coordinate cutoff rules on the frame overlay family, preserving lifts and chart-background raw
evaluations. Source: `04-calculus.tex:90–158,245–313`. -/
theorem MixedWeightedChart.exists_overlay_reevaluation (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {R O : PacketRequest m n k b}
    (hO : (X.plan array R).working.Refines O) {ι : Type}
    (T : ControlledPacketTests F b O ι)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hEv : ∀ i, ChartBackgroundEvaluation (X.jet array) X.nodes_pos (Ev i)) :
    ∃ seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
        ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i),
      (∀ i, ChartReevaluation (X.jet array) X.nodes_pos
        ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i)) ∧
      PacketFamilyCoverage (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) seed ∧
      (∀ i, (E' i).lift = (Ev i).lift) ∧
      (∀ i, ChartBackgroundEvaluation (X.jet array) X.nodes_pos (E' i)) ∧
      (∀ i sign α z, z ∈ (E' i).domain sign α →
        ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
          z ∈ ((T.test i).geometry.room sign' j).domain) := by
  let Tf := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
  let R₀ := weightedColumnRequest R O
  have hQP := X.plan_columnControls_refines array hO
  let Tq := Tf.weaken hQP rfl
  obtain ⟨H, expr, covered⟩ :=
    X.familyCoverage_of_controlled array (X.controlledCoverage array) R₀ Tq
      (fun i => RequestBoundsRestriction.chartRooms_weaken hQP
        (RequestBoundsRestriction.chartRooms_weaken (PacketRequest.frameOverlay_refines_right hO)
          (hrooms i)))
  have hc : ∀ i, ChartCovered (X.jet array) (Tf.test i) H :=
    fun i => RequestBoundsRestriction.chartRawCovered_unweaken (Tf.test i) hQP
      rfl rfl rfl (covered i)
  obtain ⟨whole, lift, terminal, window⟩ :=
    exists_chartSeed_of_coverage (X.jet array) X.nodes_pos Tf Ev H expr hc
      (X.overlay_room_controls array hO).2.2.2 (X.raw_domain_retag array)
  choose seed same sameTerminal preserve rooms using
    fun i => (whole i).exists_raw_domains_in_retained_rooms_window
  choose out replay retained using fun i =>
    exists_chartReevaluation_with_terminalLift (X.jet array) X.nodes_pos (Tf.test i)
    (seed i) (fun _ _ => Set.Subset.rfl) (fun _ t => ⟨t, rfl⟩) (fun _ _ _ => rfl)
  refine ⟨seed, out, replay, ?_, fun i => (replay i).lift.trans ((same i).trans (lift i)),
    fun i => ⟨(hEv i).1, (replay i).backgroundRaw_jet⟩, ?_⟩
  · obtain ⟨H₀, listed, ready⟩ := window
    refine ⟨H₀, listed, ?_⟩
    exact fun i z time => preserve i z (ready i z time)
  · intro i s α z hz
    rw [(replay i).domain] at hz
    obtain ⟨s, j, hj, hz'⟩ := rooms i s α z hz
    exact ⟨s, j, hj, (T.test i).weaken_domain_subset (PacketRequest.frameOverlay_refines_right hO) hz'⟩

/-- Assemble `δ`-dependent differentiated packet bounds on the frame overlay family whose
threshold retains a prescribed family threshold `Hextra`, whose sources are cutoff-only, and
whose safe columns include every ready column after `commonStart` that is `δ`-safe for `Sw`.
Source: `08-mixed.tex:1138–1225,1279–1306`; `03-separation.tex:91–112,149–205`. -/
theorem MixedWeightedChart.exists_overlay_differentiatedBounds (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (harray : array = X.array)
    {R O : PacketRequest m n k b} (hO : (X.plan array R).working.Refines O) {ι : Type}
    (T : ControlledPacketTests F b O ι)
    (hT : T.Covers (X.plan array R).comparisons)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i))
    (window : PacketFamilyCoverage (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) seed)
    (Sw : FamilyPoleSweeps (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl)
      (WeightedSweepIndex X array R))
    (hSdet : ∀ (Cw δ : ℝ) (i : ι) (u : ℝ),
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.commonStart < u →
      Sw.SafeAt Cw δ i u →
      ∀ sign (j : Fin m) (α : Space j.val),
        (X.plan array R).working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        X.LabelWeighted array sign j α → j ≤ X.binNode → ∀ (hν : 0 ≤ X.charge α)
          (l : Fin (X.poleLattices _ hν j.val).count) (q : ℤ),
          2 * δ ≤ |(X.poleLattices _ hν j.val).multiple l *
              ((X.poleRatio _ hν).value
                ((X.basePres _ hν).pointAt j.val
                  (((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).input (u : ℂ)))).re -
            ((X.poleLattices _ hν j.val).offset l +
              (X.poleLattices _ hν j.val).period l * q)|)
    (Hextra : RateThreshold m)
    (hHextra : ∀ e ∈ Hextra.comparisons,
      ∃ t ∈ (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).threshold.comparisons,
        e.1 = t.1)
    (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∃ D : DifferentiatedPacketBounds
        (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
      (∀ e ∈ Hextra.comparisons, e ∈ D.threshold.comparisons) ∧
      (∀ src : PacketSourceIndex D.toUniformPacketBounds,
        src.term.mechanism.joinIndex = none) ∧
      (∀ i u, ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.commonStart < u →
        D.threshold.Ready ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).path u →
        Sw.SafeAt ((X.plan array R).working.frameOverlay O).collarWindowConstant δ i u →
        SafeColumn (E' i) D.threshold D.constant u) := by
  let P := (X.plan array R).working.frameOverlay O
  let Tf := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
  let R₀ := weightedColumnRequest R O
  have hQP : (X.plan array R₀).working.Refines P := X.plan_columnControls_refines array hO
  have htaylor : (X.plan array R₀).working.taylorOrder = P.taylorOrder := by
    rw [X.plan_columnControls_working]; rfl
  have hlabels : (X.plan array R₀).working.labels = P.labels := by
    rw [X.plan_columnControls_working]; rfl
  have hwords : (X.plan array R₀).working.derivatives = P.derivatives := by
    rw [X.plan_columnControls_working]; rfl
  have htrans : (X.plan array R₀).working.transitions = P.transitions := by
    rw [X.plan_columnControls_working]; rfl
  have hnorms : (X.plan array R₀).working.normalizations = P.normalizations := by
    rw [X.plan_columnControls_working]; rfl
  have hinter : (X.plan array R₀).working.safeIntervalLength = P.safeIntervalLength := by
    rw [X.plan_columnControls_working]; rfl
  have hcollar : (X.plan array R₀).working.collarWindowConstant = P.collarWindowConstant := by
    rw [X.plan_columnControls_working]; rfl
  have hback : (X.plan array R₀).working.backstep = P.backstep := by
    rw [X.plan_columnControls_working]; rfl
  let Tq := Tf.weaken hQP htaylor
  let seedQ := fun i => (seed i).weaken hQP
  let EQ := fun i => (E' i).weaken hQP
  have windowQ : PacketFamilyCoverage Tq seedQ := by
    obtain ⟨H, expr, ready⟩ := window
    exact ⟨H, expr, ready⟩
  have hEQ : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (Tq.test i) (seedQ i) (EQ i) :=
    fun i => ⟨(hE i).lift, (hE i).domain, (hE i).raw_jet, (hE i).background_jet,
      (hE i).backgroundRaw_domain, (hE i).backgroundRaw_jet, (hE i).cutoff_domain,
      (hE i).cutoff_jet, (hE i).cutoff_overlap⟩
  have hcovQ : Tq.Covers (X.plan array R₀).comparisons := by
    rw [X.plan_columnControls_comparisons]
    exact hT
  have hDetQ := X.eventually_detuned_rawSafeColumn array hO T hrooms seed E' hE Sw hSdet δ hδ hδ2
  have hExtraQ : EventuallyInThreshold Tq (fun _ H => ∀ e ∈ Hextra.comparisons, e ∈ H.comparisons) :=
    ⟨0, Hextra, hHextra, fun _ _ _ hkeep => hkeep⟩
  have hCombQ := eventuallyInThreshold_and Tq hDetQ hExtraQ
  have hroomsQ : ∀ i, ChartTestRooms X.extension (Tq.test i) := by
    intro i
    have hback : (X.plan array R₀).working.backstep = O.backstep := by
      rw [X.plan_columnControls_working]
    have rooms (sign : Bool) (j : Fin m) :
        (Tq.test i).geometry.room sign j = (T.test i).geometry.room sign j :=
      (T.test i).weaken_room_of_backstep
        (hQP.trans (PacketRequest.frameOverlay_refines_right hO)) hback sign j
    unfold ChartTestRooms
    simp only [rooms]
    exact hrooms i
  obtain ⟨Bq, _, ⟨ hQsafe, hQextra⟩, hreadySeed⟩ := exists_rawPacketBounds_planned Tq EQ
    (fun i sign r _ => chartNormalization (EQ i) sign r)
    (X.plan array R₀).truncation (eventually_scale_large Tq)
    (X.eventualGrowth array R₀ Tq seedQ EQ hEQ hroomsQ)
    (X.eventualTransitions_of_cases array R₀ Tq seedQ EQ harray hcovQ hroomsQ hEQ windowQ)
    (X.eventualSources_of_defect array harray R₀ Tq hcovQ hroomsQ seedQ EQ hEQ windowQ
      (X.defectBound array R₀ Tq hcovQ hroomsQ seedQ EQ hEQ))
    _ (eventuallyInThreshold_and Tq hCombQ windowQ.event)
  obtain ⟨Bf, hBfK, hBfH, _⟩ := rawPacketBounds_unweaken hQP htaylor hlabels hwords htrans
    hnorms hinter hcollar hback rfl Tf E' Bq
  have hroom : P.ordinary.larger ⊆ X.extension.domain := (X.overlay_room_controls array hO).2.2.2
  obtain ⟨Mbg, hMbg⟩ := X.overlay_background_bounded array hO
  let bt := fun l sign j t (_ : t ∈ P.transitions) (_ : t.Matches sign j 0) =>
    sourcePrefixTruncation (((X.jet array).toCore X.nodes_pos).backgroundAtlas l).tree
      sign j 0 t.budget
  obtain ⟨D₀, _, _, _, hD₀H, _, hD₀cut⟩ := exists_chartBounds_of_rawBounds_provenance
    (X.jet array) X.nodes_pos Tf seed E' hE hroom ⟨Mbg, hMbg⟩ Bf
    (fun i z time => hreadySeed i z
      (show (Tf.test i).InWindow Bq.threshold z.re from hBfH ▸ time)) bt
    (fun l sign j t _ _ => sourcePrefixTruncation_positive _ sign j 0 t.budget)
    (fun l sign j t ht hm a ha => ((bt l sign j t ht hm).exact_terms a).mp ha |>.2)
  let K' : ℝ := max D₀.constant (Bf.constant + max 1 (Real.log (max 1 (max 0 Mbg))))
  let D := differentiatedPacketBounds_raiseConstant D₀ K' (le_max_left _ _)
    (fun i sign j z hz hr =>
      zero_le_one.trans (Bf.scale_large i sign j z hz (hD₀H ▸ hr)))
    (fun i sign j hj z hcol hdom hr =>
      zero_le_one.trans (Bf.scale_large_entering i sign j hj z hcol hdom (hD₀H ▸ hr)))
  have hDH : D.threshold = Bq.threshold := hD₀H.trans hBfH
  refine ⟨D, ?_, ?_, ?_⟩
  · intro e he
    rw [hDH]
    exact hQextra e he
  · intro src
    exact hD₀cut ⟨src.member, src.sign, src.band, src.atom, src.requested, src.word,
      src.word_requested, src.direction, src.index⟩
  · intro i u hu hready hsafe
    have hreadyQ : Bq.threshold.Ready (Tq.test i).path u := hDH ▸ hready
    have huQ : (Tq.test i).geometry.commonStart < u := by
      change ((Tf.test i).weaken hQP).geometry.commonStart < u
      rw [(Tf.test i).weaken_commonStart_of_backstep hQP hback]
      exact hu
    have hrawQ := hQsafe i u huQ hreadyQ hsafe
    have hrawF : RawSafeColumn (E' i) Bf.threshold Bf.constant u := by
      rw [hBfH, hBfK]
      exact detuned_rawSafeColumn_unweaken hQP hlabels rfl hwords hcollar hback hrawQ
    have hsafeF : SafeColumn (E' i) Bf.threshold K' u :=
      X.overlay_safeColumn_of_raw array hE hroom hMbg Bf
        (fun i z hz => D₀.coverage i z (by rw [hD₀H]; exact hz))
        (le_max_right D₀.constant _) hrawF
    change SafeColumn (E' i) D₀.threshold K' u
    rwa [hD₀H]

end Hilbert16.MixedLayers
