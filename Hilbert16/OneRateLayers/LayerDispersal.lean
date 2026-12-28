import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.PacketTestControls
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPrefixSmooth
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.LayerTransitions
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.AbsentRoomGrowth
import Hilbert16.OneRateLayers.Pending.CentralRoomGrowth
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
import Hilbert16.OneRateLayers.Pending.ChartRoomsAnchored
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EventualGrowthOfRoom
import Hilbert16.OneRateLayers.Pending.FamilyGrowth
import Hilbert16.OneRateLayers.Pending.FlagScalePerturb
import Hilbert16.OneRateLayers.Pending.LayerClockSector
import Hilbert16.OneRateLayers.Pending.LayerCoverageAssembly
import Hilbert16.OneRateLayers.Pending.LayerCoverageChart
import Hilbert16.OneRateLayers.Pending.LayerExtractDomain
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.OneRateLayers.Pending.LayerPlanFits
import Hilbert16.OneRateLayers.Pending.LayerPlanItems
import Hilbert16.OneRateLayers.Pending.LayerPlanKeeps
import Hilbert16.OneRateLayers.Pending.LayerSourcesAssembly
import Hilbert16.OneRateLayers.Pending.LiftCoherence
import Hilbert16.OneRateLayers.Pending.PrefixLateRoomGrowth
import Hilbert16.OneRateLayers.Pending.PrefixWeightedRoomGrowth
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmall
import Hilbert16.OneRateLayers.Pending.RatioDominanceBelowSide
import Hilbert16.OneRateLayers.Pending.RawDomainRetag
import Hilbert16.OneRateLayers.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.Pending.RestrictFactorBound
import Hilbert16.OneRateLayers.Pending.RoomGrowthCover
import Hilbert16.OneRateLayers.Pending.RoomGrowthUnion
import Hilbert16.OneRateLayers.Pending.SameFamilyPlanned
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.OneRateLayers.Pending.WeightedDefect
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.PlanTaylorOrder
import Hilbert16.OneRateLayers.RawPlanning
/-!
# The flag dispersal of a one-rate layer jet

Along a flag substitution write the primary clock as `q = q₀ (1 + Θ)` with
`q₀ = A₀ Z_i` for its leading node `i`; `Θ` is a finite sum of strict-small
shift monomials with first index greater than `i` times bounded analytic
factors, and `h₀ = q₀⁻¹` is a strict-small shift monomial with first index
`σ(i) > i`. Up to band `i` the raw functions are the actual holomorphic output;
at the `i` fringe the charge description is taken to a large fixed order with the
layer exponential kept as its exact affine shift; later bands Taylor-extract
their first-index small arguments, and the optimal order of the inverse-clock
series is frozen on fixed-factor bins of `|q₀|` and retired at `σ(i)`.

Source: `07-regular.tex:433–641`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

section RawBounds

variable (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
  (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (R' : PacketRequest m n k b)
  {ι : Type} (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
  (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))

/-- Raw growth of the present labels of the bands after the first index
`σ(i)` of `h₀`, on whole bands below their sides, at one constant and threshold
of the family. Here every truncation weight is one and only finitely many
inverse-clock degrees enter, so the raw function is holomorphic: a finite sum
of first-index Taylor coefficients of the layer value (bounded on fixed disks
in the early arguments, the room `|Θ| < 1/4` keeping a fixed distance from
`Θ = -1`, the bounded arguments in the library box) times shift powers
`exp (-∑_{l ≥ j} ν_l Z_l)` of modulus at most `exp (C Re Z_j)` below the side
(inward buffer of the band). Independent derivatives by Cauchy estimates on
complex balls of radius `exp (-C f_j(u))` about the test input, on which the
scales from node `j` on move by little (`flagScaleVector_perturb`) and the late
arguments by a relative factor close to one.
Source: `07-regular.tex:459–509,528–557`. -/
theorem layer_prefixLateRoomGrowth (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i)) :
    RawRoomGrowthOn T E' fun sign j α =>
      layerLabelPrefix X C A word sign j α ∧ layerInverseIndex A < j.val :=
  layer_prefixLateRoomGrowth_of_ball X C hC A word R' T seed E' hE

/-- Raw growth of the present labels of the bands `i < j ≤ σ(i)` on whole
bands below their sides, at one constant and threshold of the family. The raw
function is the weighted series `∑_d ψ (p_κ |q₀| - d) · extract_d`. Below the
side of a non-root band the leading scale of `f_i` dominates its later scales
uniformly (`chart_ratio_dominance_belowSide`), so `|h₀| ≤ C` and
`log |q₀| ≤ C Re Z_j + C`; the series converges with all fixed derivatives
because `ψ` is doubly exponentially small beyond the optimal order and the
Gevrey proportion bounds the terms before it. Derivatives: write
`|q₀|² = A₀² Z_i(x) · conj (Z_i (conj y))` at `y = conj x`, a holomorphic
function of `(x, y)`; the analytic step `ψ` is bounded on the strip
`|Im v| ≤ π/4` with the same decay, so on bidisks of radius `exp (-C Re Z_j)`
(which keep `Im (p_κ |q₀|)` in that strip and the late arguments close to their
values) the series is holomorphic in `(x, y)` with modulus `exp (C Re Z_j)`;
real independent derivatives of `x ↦ G (x, conj x)` cost `exp (C' Re Z_j)`.
Source: `07-regular.tex:459–526,528–557`. -/
theorem layer_prefixWeightedRoomGrowth (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i)) :
    RawRoomGrowthOn T E' fun sign j α =>
      layerLabelPrefix X C A word sign j α ∧ j.val ≤ layerInverseIndex A :=
  layer_prefixWeightedRoomGrowth_of_bidisk X C hC A word R' T seed E' hE

/-- Raw growth of the present labels after the leading node on whole bands
below their sides: the bands after `σ(i)`, where the raw functions are
holomorphic, and the bands up to `σ(i)`, where the truncation weights enter.
Source: `07-regular.tex:449–509,528–557`. -/
theorem layer_prefixRoomGrowth (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i)) :
    RawRoomGrowthOn T E' (layerLabelPrefix X C A word) :=
  rawRoomGrowthOn_of_cover T E' (layer_prefixLateRoomGrowth X C hC A word R' T seed E' hT hE)
    (layer_prefixWeightedRoomGrowth X C hC A word R' T seed E' hT hE)
    (fun sign j α h => by
      by_cases hj : layerInverseIndex A < j.val
      · exact Or.inl ⟨h, hj⟩
      · exact Or.inr ⟨h, by omega⟩)

/-- Raw growth of the layer jet on whole bands below their sides, after any
requested independent derivatives, at one constant and threshold of the family:
the central labels up to the leading node, the present labels after it, and
the absent labels, whose raw functions vanish.
Source: `07-regular.tex:528–557`. -/
theorem layer_roomGrowth (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i)) :
    RawRoomGrowth T E' :=
  rawRoomGrowth_of_cover T E' (layer_centralRoomGrowth X C hC A word R' T seed E' hE)
    (layer_prefixRoomGrowth X C hC A word R' T seed E' hT hE)
    (layer_absentRoomGrowth X C hC A word R' T seed E' hE) (layerLabel_cover X C A word)

/-- Raw growth of the layer jet on whole bands, its improvement on the band's
own fringe, and safety of every column including the entering collars, after
any requested independent derivatives. Source: `07-regular.tex:528–557`. -/
theorem layer_eventualGrowth (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i)) :
    EventuallyInThreshold T fun K H =>
      (∀ i sign (j : Fin m) (α : Space j.val),
        (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        ∀ word' ∈ (layerRequestPlan X C hC A word R').working.derivatives, ∀ z,
          z ∈ ((T.test i).geometry.room sign j).belowSide →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet word' z) ≤
            K * (((T.test i).geometry.determination sign j).scale j z).re +
              K * (T.test i).path.enteringExceptional j) ∧
      (∀ i sign (j : Fin m) (α : Space j.val),
        (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        ∀ word' ∈ (layerRequestPlan X C hC A word R').working.derivatives, ∀ z,
          z ∈ ((T.test i).geometry.room sign j).fringe →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet word' z) ≤
            K * (((T.test i).geometry.determination sign j).scale j z).re) ∧
      ∀ i u, (T.test i).path.start < u → H.Ready (T.test i).path u →
        RawSafeColumn (E' i) H K u :=
  eventualGrowth_of_roomGrowth T E' (layer_roomGrowth X C hC A word R' T seed E' hT hE)

/-- Differentiated transitions of the layer jet, on both sides and with their
extracted exponential factors, for the plan's truncations: at the leading
fringe the actual output against the charge description to a large fixed
charge (charge remainder `≤ C |q|^C |e^{-q}|^{K+1}`, optimal error
`exp (-c |q|)`, and `Re Z_i / |Z_i| → 0` there); at later fringes the
first-index Taylor remainders of the presentation (each current-first
monomial costs `exp (-c Re Z_j)` on its owning fringe); at `σ(i)` the small
optimal proportion `|∑_{a ≥ J} F_a h₀^a| ≤ C_J |h₀|^J`; independent
derivatives by Cauchy estimates absorbed by deeper budgets. The transitions
use the plan's truncations (cutoff `max 0 budget + 1`).
Source: `07-regular.tex:449–509,535–557`. -/
theorem layer_eventualTransitions (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (window : PacketFamilyCoverage T seed) :
    EventuallyInThreshold T fun K H =>
      ∀ t (ht : t ∈ (layerRequestPlan X C hC A word R').working.transitions),
        ∃ U : UniformTransition T E' t H K,
          U.truncation = (layerRequestPlan X C hC A word R').truncation t ht :=
  layer_eventualTransitions_of_cases X C hC A word R' T seed E' hT hE window

/-- Anti-Cauchy–Riemann sources of the layer jet: only the truncation weights
of bands `i < j ≤ σ(i)` change, with cost `U = e^{Re f_i}` (a permitted
cutoff cost at the dependent node `i`); neighbouring truncation orders differ
by `O(e^{-c U})` with each fixed derivative; raw factors, interpolation
derivatives and normalizations have logarithmic size `o(U)` there since
`Re Z_j + f_j = o(U)`. Bands up to `i` and from `σ(i)` on are holomorphic.
Source: `07-regular.tex:511–526,535–557`; `03-separation.tex:174–204`. -/
theorem layer_eventualSources (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (window : PacketFamilyCoverage T seed) :
    EventuallyInThreshold T fun K H =>
      Nonempty (RawSourceBounds T E' H K (fun i sign r _ => chartNormalization (E' i) sign r)) :=
  layer_sources_of_defect X C hC A word R' T seed E' hT hrooms hE window
    (layer_weightedDefect_bound X C hC A word R' T seed E' hT hrooms hE)

/-- Raw-label bounds of the layer jet on every controlled family of a layer
plan, for any chart re-evaluation, assembled at one constant and threshold,
with the plan's truncations. Source: `07-regular.tex:511–641`. -/
theorem layer_plannedRawBounds (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (window : PacketFamilyCoverage T seed) :
    ∃ B : RawPacketBounds T E', (∀ t ht,
      (B.transition t ht).truncation = (layerRequestPlan X C hC A word R').truncation t ht) ∧ B.EveryColumn ∧
        ∀ i (z : ℂ), (T.test i).InWindow B.threshold z.re →
          (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z :=
  exists_rawPacketBounds_planned_everyColumn_with T E' (fun i sign r _ => chartNormalization (E' i) sign r)
    (layerRequestPlan X C hC A word R').truncation
    (eventually_scale_large T) (layer_eventualGrowth X C hC A word R' T seed E' hT hE)
    (layer_eventualTransitions X C hC A word R' T seed E' hT hE window)
    (layer_eventualSources X C hC A word R' T seed E' hT hrooms hE window) _ window.event

/-- Raw-label bounds of the layer jet on every controlled family of a layer
plan, for any chart re-evaluation, assembled at one constant and threshold.
Source: `07-regular.tex:511–641`. -/
theorem layer_rawBounds (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (window : PacketFamilyCoverage T seed) :
    ∃ B : RawPacketBounds T E', B.EveryColumn := by
  obtain ⟨B, _, hB, _⟩ := layer_plannedRawBounds X C hC A word R' T seed E' hT hrooms hE window
  exact ⟨B, hB⟩

/-- Differentiated bounds of the layer jet on a chart re-evaluation of every
controlled family of a layer plan, on that same family, with the plan's
truncations of the extracted tree and of the constant background trees and
every admissible column safe. Source: `07-regular.tex:511–641`;
`03-separation.tex:91–112`. -/
theorem layer_chartBounds (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (window : PacketFamilyCoverage T seed) :
    ∃ D : DifferentiatedPacketBounds T E',
      (∀ t ht, (D.transition t ht).truncation =
        (layerRequestPlan X C hC A word R').truncation t ht) ∧
      (∀ l sign j t ht matchAt, (D.background_transition l sign j t ht matchAt).truncation =
        (layerRequestPlan X C hC A word R').backgroundTruncation l sign j t ht matchAt) ∧
      ∀ i u, (T.test i).path.start < u → D.threshold.Ready (T.test i).path u →
        SafeColumn (E' i) D.threshold D.constant u := by
  obtain ⟨B, hB, hEvery, covered⟩ := layer_plannedRawBounds X C hC A word R' T seed E' hT hrooms hE window
  obtain ⟨D, h1, h2, h3⟩ := exists_chartBounds_of_rawBounds (layerJet X C hC A word)
    (layerMap_nodes_pos A) T seed E' hE (layerRequestPlan_chart X C hC A word R')
    (layerRequestPlan_background_bounded X C hC A word R') B
    covered
    (layerRequestPlan X C hC A word R').backgroundTruncation
    (fun l sign j t _ _ => sourcePrefixTruncation_positive _ sign j 0 t.budget)
    (layerRequestPlan X C hC A word R').backgroundTruncation_terms
  exact ⟨D, fun t ht => (h1 t ht).trans (hB t ht), h2, h3 hEvery⟩

end RawBounds

/-- Label growth of the layer jet on every controlled family at constants
depending on the smaller request only: with explicit shift factors removed a
fixed coefficient is bounded on smaller argument disks, and remaining shifts
have modulus at most `exp(C Re Z_j)` on band `j`.
Source: `07-regular.tex:528–533,568–600`. -/
theorem exists_layerFamilyGrowth (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    ∃ g : PacketRequest m n k b → ℝ,
      FamilyLabelGrowth (layerJet X C hC A word) (layerMap_nodes_pos A) g :=
  ⟨fun L => (layer_familyLabelGrowth X C hC A word L).choose,
    fun R ι Tf Ev L hEv hL => (layer_familyLabelGrowth X C hC A word L).choose_spec.2 R ι Tf Ev hEv hL⟩


/-- Up to the leading band the complex clock stays in the passage sector on
the far rooms of every chart-room test of a layer plan, at thresholds
depending on the request and the common geometry controls: on band `j ≤ i`
the flag scales at the test input are the scales of the band determination
(chart backgrounds), the clock is `A₀ Z_i (1 + Θ)`, side dominance of the
leading node, kept above the side within twice the minimal side width and
propagated to the lower bands, gives `Re q ≥ c Re Z_i` by the plan's side
weight, and `log |q| = o (Re Z_i)` by the retained buffer.
Source: `07-regular.tex:62–136,449–455`; `02-flags.tex:581–634`;
`04-calculus.tex:141–158`. -/
theorem layer_clock_sector (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) (M : ℝ) (p : ℕ) (ε : VanishingModulus) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b (layerRequestPlan X C hC A word R').working,
        ChartTestRooms (layerChartExtension A) T → T.geometry.constant ≤ M →
        T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, j.val ≤ (layerLeadNode A).val →
          z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock
            (T.input z) ∈ clockSector Φ.sectorThreshold Φ.sectorSlope := by
  obtain ⟨K₀, hK₀⟩ := LayerChartData.exists_restrict_clock_bound (layerBaseChartData A)
    (layerChartRadius_pos A) ((Metric.ball_subset_ball (by linarith [layerChartRadius_pos A])).trans
      (ball_layerChartRadius A))
  refine layerClock_sector Φ A _ _ (layerRequestPlan X C hC A word R').working
    ((le_add_of_nonneg_right (layerPresentationSideWeight_nonneg A)).trans
      (layerRequestPlan_sideWeight X C hC A word R'))
    K₀ ?_ M p ε
  intro T sign j z hz
  exact hK₀ _ (fitPlanRoom_inside _ _ (isOpen_layerPlanRoom X C hC A word _)
    (germ_mem_layerPlanRoom X C hC A word _) ((T.room_ordinary_range hz).2)).1.1

/-- After the leading band the presentation point of the test input lies in
the presentation room on the far rooms of every chart-room test of a layer
plan: the early small arguments are set to zero, the later ones are actual
values, and `|Θ| < 1/4` because the ratios `Z_l / Z_i` and `h₀` are
strict-small at large gaps and clocks.
Source: `07-regular.tex:433–509`; `04-calculus.tex:141–158`. -/
theorem layer_presentation_coverage (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) (M : ℝ) (p : ℕ) (ε : VanishingModulus) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b (layerRequestPlan X C hC A word R').working,
        ChartTestRooms (layerChartExtension A) T → T.geometry.constant ≤ M →
        T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, (layerLeadNode A).val < j.val →
          z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          T.input z ∈ (layerPresentation X C word (layerChartData A) 0 0).extractDomain j.val := by
  have hball : Metric.ball (complexify b) (2 * layerChartRadius A) ⊆ (layerBaseChartData A).ordinaryDomain :=
    (Metric.ball_subset_ball (by linarith [layerChartRadius_pos A])).trans (ball_layerChartRadius A)
  obtain ⟨K₀, hK₀⟩ := LayerChartData.exists_restrict_clock_bound (layerBaseChartData A)
    (layerChartRadius_pos A) hball
  obtain ⟨K₁, hK₁⟩ := exists_layerFactor_restrict_bound (layerBaseChartData A)
    (layerChartRadius_pos A) hball
  have hroom : ∀ (T : PacketTest F n b (layerRequestPlan X C hC A word R').working) sign (j : Fin m) z,
      z ∈ (T.geometry.room sign j).domain →
        T.ordinary.value z ∈ layerPlanRoom X C hC A word
          (buildInitialSourcePlan (layerCore X C hC A word) R').toPlannedPacketRequest.working :=
    fun T sign j z hz => fitPlanRoom_inside _ _ (isOpen_layerPlanRoom X C hC A word _)
      (germ_mem_layerPlanRoom X C hC A word _) ((T.room_ordinary_range hz).2)
  have hop : ∀ (T : PacketTest F n b (layerRequestPlan X C hC A word R').working) z,
      complexOrdinaryPart (T.input z) = T.ordinary.value z := fun T z => by
    funext l
    simp [complexOrdinaryPart, PacketTest.input]
  have hK₀' : ∀ w ∈ (layerChartData A).ordinaryDomain,
      ‖(layerChartData A).clock.value w‖ ≤ max K₀ 0 := fun w hw => (hK₀ w hw).trans (le_max_left _ _)
  have hδ : 0 < 1 / (4 * (1 + ∑ l, |layerRatioCoeff A l| + max K₀ 0)) := by
    positivity
  obtain ⟨H, hHc, hH⟩ := presentation_argument_small (layerPresentation X C word (layerChartData A) 0 0)
    (layerRequestPlan X C hC A word R').working K₁
    (fun T sign j z hz t => hK₁ _ (hroom T sign j z hz).1.1 t)
    (fun t h => ((le_layerPresentationSideWeight A t h).trans
      (le_add_of_nonneg_left (layerPlanSideWeight_nonneg A))).trans
        (layerRequestPlan_sideWeight X C hC A word R'))
    M p ε hδ
  refine ⟨H, hHc, fun T hT hM hb hp hε sign j z _ hz hR => ?_⟩
  refine layerPresentation_mem_extractDomain X C word (layerChartData A) j.val (K₀ := max K₀ 0) ?_ ?_
    (fun t ht => hH T hT hM hb hp hε sign j z hz hR t ht)
  · rw [hop]; exact (hroom T sign j z hz).1
  · rw [hop]; exact hK₀' _ (hroom T sign j z hz).1.1

/-- The rooms of sufficiently far chart-room tests of every layer plan lie in
the domains of the requested layer raw functions: the clock stays in the
passage sector up to band `i`, the bounded arguments and the ordinary room stay
in their boxes, and the dispersal's formulas are defined on the later bands.
Source: `07-regular.tex:62–136,433–509`; `04-calculus.tex:90–158`. -/
theorem layerJet_coverage (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    ChartCoverage (layerJet X C hC A word) (layerMap_nodes_pos A) (layerRequestPlan X C hC A word) :=
  layerRawJet_coverage X C hC A word _ _ _ _
    (fun R' T sign j z hz => by
      have inside := fitPlanRoom_inside _ _ (isOpen_layerPlanRoom X C hC A word _)
        (germ_mem_layerPlanRoom X C hC A word _) (T.room_ordinary_range hz).2
      exact ⟨inside.1, inside.2.1⟩)
    (layer_clock_sector X C hC A word) (layer_presentation_coverage X C hC A word)

/-- The selected representatives use the original lifts and the
coverage threshold for this controlled family. The chart estimates
are applied to those representatives on the same tests.
Source: 03-separation.tex:91–147, 04-calculus.tex:46–77,95–158 and
07-regular.tex:511–641. -/
theorem layer_chartFamilyBounds (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    ChartFamilyBounds (layerJet X C hC A word) (layerMap_nodes_pos A)
      (layerRequestPlan X C hC A word) := by
  intro R' ι T hT hrooms Ev hEv
  obtain ⟨H, expr, raw⟩ := layerJet_coverage X C hC A word R' T.commonBound
    (max T.bufferBound T.polylogBound) T.geometry_error
  obtain ⟨seed, lifts, _, window⟩ := exists_chartSeed_of_coverage
    (layerJet X C hC A word) (layerMap_nodes_pos A) T Ev H expr
    (fun i => raw (T.test i).errorFromStart (hrooms i) (T.geometry_bound i)
      ((T.buffer_bound i).trans (le_max_left _ _)) ((T.polylog_bound i).trans (le_max_right _ _))
      (T.errorFromStart_error_le i)) (layerRequestPlan_chart X C hC A word R')
    (layerJet_raw_domain_retag X C hC A word)
  choose E' hE _terminal using fun i => exists_chartReevaluation_with_terminalLift
    (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i) (seed i)
    (fun _ _ => Set.Subset.rfl) (fun _ t => ⟨t, rfl⟩) (fun _ _ _ => rfl)
  obtain ⟨D, _, _, _⟩ := layer_chartBounds X C hC A word R' T seed E' hT hrooms hE window
  exact ⟨E', ⟨D⟩, fun i => (hE i).lift.trans (lifts i),
    fun i => ⟨(hEv i).1, (hE i).backgroundRaw_jet⟩⟩

/-- Safe-column responses of the layer jet on every controlled family, keeping
its paths and anchors: the family narrowed to chart rooms beyond its coverage threshold, with the
chart packets and the truncation weights re-evaluated, the chart background packets bounded by
their jets on the plan rooms and the raw labels by `layer_rawBounds`.
Source: `07-regular.tex:511–641`. -/
theorem layer_anchoredResponses (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    AnchoredSafeResponses (layerCore X C hC A word) (layerRequestPlan X C hC A word) :=
  anchoredSafeResponses_of_chartRooms (layerJet X C hC A word) (layerMap_nodes_pos A) (layerRequestPlan X C hC A word)
    (layerJet_coverage X C hC A word) (layerRequestPlan_chart X C hC A word)
    (layerRequestPlan_background_bounded X C hC A word)
    (fun R' _ T hT hrooms seed E' hE window => layer_rawBounds X C hC A word R' T seed E' hT hrooms hE window)
    (fun _ _ => rfl) (fun _ t => ⟨t, rfl⟩) (fun _ _ _ => rfl)

/-- Planned responses of the layer jet on every controlled family: the same
family re-evaluated as in `layer_anchoredResponses`, its transitions using the
plan's truncations of the extracted tree and of the constant background trees,
and its label growth at the family growth constants.
Source: `07-regular.tex:511–641`; `03-separation.tex:91–112`. -/
theorem layer_plannedResponses (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    PlannedResponsesOn (layerCore X C hC A word) (layerRequestPlan X C hC A word)
      (fun _ _ T => ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
      (fun L => (exists_layerFamilyGrowth X C hC A word).choose L.shapeRep) :=
  plannedResponses_of_chart (layerJet X C hC A word) (layerMap_nodes_pos A) (layerRequestPlan X C hC A word) _
    (by
      intro R ι Tf hrooms
      obtain ⟨H, hH, hcov⟩ := layerJet_coverage X C hC A word R Tf.commonBound
        (max Tf.bufferBound Tf.polylogBound) Tf.geometry_error
      exact ⟨H, hH, fun i => hcov (Tf.test i).errorFromStart (hrooms i) (Tf.geometry_bound i)
        ((Tf.buffer_bound i).trans (le_max_left _ _))
        ((Tf.polylog_bound i).trans (le_max_right _ _)) (Tf.errorFromStart_error_le i)⟩) (layerRequestPlan_chart X C hC A word)
    (layerRequestPlan_background_bounded X C hC A word)
    (fun R' _ T hT hrooms seed E' hE window =>
      (layer_plannedRawBounds X C hC A word R' T seed E' hT hrooms hE window).imp (fun _ h => h.1))
    (exists_layerFamilyGrowth X C hC A word).choose_spec.shapeRep
    (fun _ _ => rfl) (fun _ t => ⟨t, rfl⟩) (fun _ _ _ => rfl)
    (layerJet_raw_domain_retag X C hC A word)
    (fun R' l sign j t _ _ => sourcePrefixTruncation_positive _ sign j 0 t.budget)

/-- The chart dispersal of the layer jet, from its column certificates on the frame overlays
(`layer_chartColumnStructure`, Pending/LayerColumnCertificate.lean). -/
def layerChartDispersal (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (hcol : NumericalChartColumnStructure (layerJet X C hC A word) (layerMap_nodes_pos A)
      (layerRequestPlan X C hC A word)) :
    ChartDispersal A word (layerExtractedArray X C A word) (layerChartExtension A) where
  toFlagRawJet := layerJet X C hC A word
  nodes_pos := layerMap_nodes_pos A
  cutoff_values := fun _ _ _ => rfl
  cutoff_tags := fun _ t => ⟨t, rfl, fun _ => subset_rfl⟩
  plan := layerRequestPlan X C hC A word
  plan_joins := fun _ => rfl
  ordinary_room := layerRequestPlan_ordinary_room X C hC A word
  ordinary_chart := layerRequestPlan_chart X C hC A word
  ordinary_chart_closure := layerRequestPlan_closure X C hC A word
  coherenceOrder := 0
  coherence := packetCoherence_of_injective_lift _ (fun _ _ h => h) _
  plan_comparisons := fun _ => rfl
  plan_later := fun _ R' h => raisePlanTaylorOrder_later _ 1 (fitPlanRoom_later _ _ (isOpen_layerPlanRoom X C hC A word _)
    (germ_mem_layerPlanRoom X C hC A word _) h
    (buildInitialSourcePlan_laterExtension (layerCore X C hC A word) (R := R') h))
  plan_keeps := layerRequestPlan_keeps X C hC A word
  plan_fits := layerRequestPlan_fits X C hC A word
  plan_items := layerRequestPlan_items X C hC A word
  plan_held := layerRequestPlan_held X C hC A word
  planned := layer_plannedResponses X C hC A word
  chart_bounds := layer_chartFamilyBounds X C hC A word
  columnStructure := hcol
  growthBound := fun L => (exists_layerFamilyGrowth X C hC A word).choose L.shapeRep
  growthBound_sameShape := shapeRep_comp_sameShape _
  growth := FamilyLabelGrowth.growthFrom (exists_layerFamilyGrowth X C hC A word).choose_spec.shapeRep 0
  coverageBox := (layerChartExtension A).domain
  coverageBox_open := (layerChartExtension A).domain_open
  coverageBox_germ := (layerChartExtension A).ball_domain b (Metric.mem_ball_self (layerChartExtension A).radius_positive)
  plan_coverageBox := layerRequestPlan_chart X C hC A word
  family_coverage := by
    intro R ι Tf hrooms
    obtain ⟨H, hH, hcov⟩ := layerJet_coverage X C hC A word R Tf.commonBound
      (max Tf.bufferBound Tf.polylogBound) Tf.geometry_error
    exact ⟨H, hH, fun i => hcov (Tf.test i).errorFromStart (hrooms i) (Tf.geometry_bound i)
      ((Tf.buffer_bound i).trans (le_max_left _ _))
      ((Tf.polylog_bound i).trans (le_max_right _ _)) (Tf.errorFromStart_error_le i)⟩
  coverage := by
    intro R M p epsilon
    obtain ⟨H, hH, hcov⟩ := layerJet_coverage X C hC A word R M p epsilon
    refine ⟨H, hH, ?_⟩
    intro T hc hrooms
    rcases hc with ⟨_hbox, _hbackground, _him, _hjet, _hder, _hvert, _hfree,
      hM, hbuf, hpoly, herr, _href, _hord⟩
    exact hcov T.errorFromStart hrooms hM hbuf hpoly (T.errorFromStart_error_le _ herr)
  coverage_chart := layerJet_coverage_chart X C hC A word

#print axioms layerJet_coverage

end Hilbert16.OneRateLayers
