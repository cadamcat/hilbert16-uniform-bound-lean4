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
import Hilbert16.CleanRoom.Calculus.AngularMixedDefectRate
import Hilbert16.CleanRoom.Calculus.AngularMixedSources
import Hilbert16.CleanRoom.Calculus.AngularRawBoundsPrecision
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Growth
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.DetunedSafeColumn
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PlanControls
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PoleSweeps
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.Transitions
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.EventuallyMap
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.OneRateLayers.PlanRoom
/-! # The prescribed rates of the detuned mixed overlay bounds

Changing the column controls retains the finite labels and derivative
words. Hence the source precision survives assembly and transport to
the overlay. Raising the constant for the safe-column read keeps the
same source and join rates.
Source: 08-mixed.tex:1138–1225,1279–1306; 03-separation.tex:91–112,149–205;
04-calculus.tex:90–158,455–489.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers Hilbert16.CleanRoom

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The detuned overlay bounds retain both rates on the chosen evaluation. -/
theorem MixedWeightedChart.exists_overlay_differentiatedBounds_atItems (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (harray : array = X.array)
    (inventory : Finset (Bool × PacketLabel m)) (depth : ℕ) :
    ∃ precision : ℝ, 0 < precision ∧ ∀ R : PacketRequest m n k b,
    requestedMainLabels (X.plan array R).working ⊆ inventory →
    (X.plan array R).working.derivatives.sup List.length ≤ depth → ∀ {O : PacketRequest m n k b}
    (hO : (X.plan array R).working.Refines O) {ι : Type}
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
    (δ : ℝ) (_hδ : 0 < δ) (_hδ2 : δ ≤ 1 / 2),
    ∃ D : DifferentiatedPacketBounds
        (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
      D.sourcePrecision = precision ∧ D.joinPrecision = 1 ∧
      (∀ e ∈ Hextra.comparisons, e ∈ D.threshold.comparisons) ∧
      (∀ src : PacketSourceIndex D.toUniformPacketBounds,
        src.term.mechanism.joinIndex = none) ∧
      (∀ i u, ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.commonStart < u →
        D.threshold.Ready ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).path u →
        Sw.SafeAt ((X.plan array R).working.frameOverlay O).collarWindowConstant δ i u →
        SafeColumn (E' i) D.threshold D.constant u) ∧
      (∀ t ht, (D.transition t ht).truncation =
        sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree t.sign t.band t.prefixValues t.budget) ∧
      ∀ l sign j t ht matchAt, (D.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation (((X.jet array).toCore X.nodes_pos).backgroundAtlas l).tree sign j 0 t.budget := by
  let J := depth + 1
  obtain ⟨rate, hrate, readRate⟩ :=
    MixedWeightedChart.DefectBoundAux.defectBound_of_labels X array inventory J
  refine ⟨min rate 1, lt_min hrate one_pos, ?_⟩
  intro R limited bounded O hO ι T hT hrooms seed E' hE window Sw hSdet Hextra hHextra δ hδ hδ2
  let W := (X.plan array R).working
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
  have requested : requestedMainLabels (X.plan array R₀).working ⊆ requestedMainLabels W := by
    rw [X.plan_columnControls_working] <;> exact Finset.Subset.rfl
  have order : (X.plan array R₀).working.derivatives.sup List.length + 1 ≤ J := by
    rw [hwords] <;> exact Nat.add_le_add_right bounded _
  have defect := readRate R₀ (requested.trans limited) order Tq seedQ EQ hroomsQ hEQ
  have sources := X.eventualSources_of_defect_with_precision array harray R₀ Tq hroomsQ seedQ EQ hEQ
    windowQ hrate (eventuallyInThreshold_mono defect fun _ _ h i sign j α hmem => h sign j α hmem i)
  obtain ⟨Bq, hBqtr, rawPrecision, ⟨hQsafe, hQextra⟩, hreadySeed⟩ :=
    exists_rawPacketBounds_planned_with_precision Tq EQ
    (fun i sign r _ => chartNormalization (EQ i) sign r)
    (X.plan array R₀).truncation (eventually_scale_large Tq)
    (X.eventualGrowth array R₀ Tq seedQ EQ hEQ hroomsQ)
    (X.eventualTransitions_of_cases array R₀ Tq seedQ EQ harray hcovQ hroomsQ hEQ windowQ)
    (min rate 1) sources
    _ (eventuallyInThreshold_and Tq hCombQ windowQ.event)
  obtain ⟨Bf, hBfK, hBfH, transportPrecision, _, hBftr⟩ := rawPacketBounds_unweaken_truncation_with_precision hQP htaylor hlabels hwords htrans
    hnorms hinter hcollar hback rfl Tf E' Bq
  have hroom : P.ordinary.larger ⊆ X.extension.domain := (X.overlay_room_controls array hO).2.2.2
  obtain ⟨Mbg, hMbg⟩ := X.overlay_background_bounded array hO
  let bt := fun l sign j t (_ : t ∈ P.transitions) (_ : t.Matches sign j 0) =>
    sourcePrefixTruncation (((X.jet array).toCore X.nodes_pos).backgroundAtlas l).tree
      sign j 0 t.budget
  obtain ⟨D₀, hD₀tr, hD₀bt, _, hD₀H, _, hD₀cut, sourceEq, joinEq, _⟩ := exists_chartBounds_of_rawBounds_numerical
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

  refine ⟨D, sourceEq.trans (transportPrecision.trans rawPrecision), joinEq,
    ?_, ?_, ?_, fun t ht => (hD₀tr t ht).trans ((hBftr t ht).trans (hBqtr t _)),
    fun l sign j t ht matchAt => hD₀bt l sign j t ht matchAt⟩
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

/-- Read the finite inventory at a single prescribed request. -/
theorem MixedWeightedChart.exists_overlay_differentiatedBounds_atPrecision (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (harray : array = X.array)
    (R : PacketRequest m n k b) :
    ∃ precision : ℝ, 0 < precision ∧ ∀ {O : PacketRequest m n k b}
    (hO : (X.plan array R).working.Refines O) {ι : Type}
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
    (δ : ℝ) (_hδ : 0 < δ) (_hδ2 : δ ≤ 1 / 2),
    ∃ D : DifferentiatedPacketBounds
        (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E',
      D.sourcePrecision = precision ∧ D.joinPrecision = 1 ∧
      (∀ e ∈ Hextra.comparisons, e ∈ D.threshold.comparisons) ∧
      (∀ src : PacketSourceIndex D.toUniformPacketBounds,
        src.term.mechanism.joinIndex = none) ∧
      (∀ i u, ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.commonStart < u →
        D.threshold.Ready ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).path u →
        Sw.SafeAt ((X.plan array R).working.frameOverlay O).collarWindowConstant δ i u →
        SafeColumn (E' i) D.threshold D.constant u) ∧
      (∀ t ht, (D.transition t ht).truncation =
        sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree t.sign t.band t.prefixValues t.budget) ∧
      ∀ l sign j t ht matchAt, (D.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation (((X.jet array).toCore X.nodes_pos).backgroundAtlas l).tree sign j 0 t.budget := by
  let W := (X.plan array R).working
  obtain ⟨precision, positive, serve⟩ :=
    MixedWeightedChart.exists_overlay_differentiatedBounds_atItems X array harray (requestedMainLabels W) (W.derivatives.sup List.length)
  exact ⟨precision, positive, serve R Finset.Subset.rfl le_rfl⟩

#print axioms MixedWeightedChart.exists_overlay_differentiatedBounds_atItems

#print axioms MixedWeightedChart.exists_overlay_differentiatedBounds_atPrecision

end Hilbert16.MixedLayers
