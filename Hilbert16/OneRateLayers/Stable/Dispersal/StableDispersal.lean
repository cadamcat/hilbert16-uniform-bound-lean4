import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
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
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
import Hilbert16.OneRateLayers.Pending.ChartRoomsAnchored
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EventualGrowthOfRoom
import Hilbert16.OneRateLayers.Pending.FlagScalePerturb
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.LiftCoherence
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmall
import Hilbert16.OneRateLayers.Pending.RatioDominanceBelowSide
import Hilbert16.OneRateLayers.Pending.RoomGrowthCover
import Hilbert16.OneRateLayers.Pending.RoomGrowthUnion
import Hilbert16.OneRateLayers.Pending.SameFamilyPlanned
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.PlanTaylorOrder
import Hilbert16.OneRateLayers.RawPlanning
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.ChartRestriction
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.AbsentRoomGrowth
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.CentralRoomGrowth
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.FamilyGrowth
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.PrefixLateRoomGrowth
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.PrefixWeightedRoomGrowth
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RawDomainRetag
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictFactorBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableClockSector
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableCoverageAssembly
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableCoverageChart
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableExtractDomain
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StablePlanFits
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StablePlanItems
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StablePlanKeeps
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableSourcesAssembly
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedDefect
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixSmooth
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableTransitions
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The flag dispersal of a one-rate stable jet

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.

Along a flag substitution write the primary clock as `q = q₀ (1 + Θ)` with
`q₀ = A₀ Z_i` for its leading node `i`; `Θ` is a finite sum of strict-small
shift monomials with first index greater than `i` times bounded analytic
factors, and `h₀ = q₀⁻¹` is a strict-small shift monomial with first index
`σ(i) > i`. Up to band `i` the raw functions are the actual holomorphic output;
at the `i` fringe the charge description is taken to a large fixed order with the
endpoint damping kept as its exact affine shift; later bands Taylor-extract
their first-index small arguments, and the optimal order of the inverse-clock
series is frozen on fixed-factor bins of `|q₀|` and retired at `σ(i)`.

Source: `07-regular.tex:433–641`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

section RawBounds

variable (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
  (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) (R' : PacketRequest m n k b)
  {ι : Type} (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
  (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))

/-- Raw growth of the present labels of the bands after the first index
`σ(i)` of `h₀`, on whole bands below their sides, at one constant and threshold
of the family. Here every truncation weight is one and only finitely many
inverse-clock degrees enter, so the raw function is holomorphic: a finite sum
of first-index Taylor coefficients of the stable value (bounded on fixed disks
in the early arguments, the room `|Θ| < 1/4` keeping a fixed distance from
`Θ = -1`, the bounded arguments in the library box) times shift powers
`exp (-∑_{l ≥ j} ν_l Z_l)` of modulus at most `exp (C Re Z_j)` below the side
(inward buffer of the band). Independent derivatives by Cauchy estimates on
complex balls of radius `exp (-C f_j(u))` about the test input, on which the
scales from node `j` on move by little (`flagScaleVector_perturb`) and the late
arguments by a relative factor close to one.
Source: `07-regular.tex:459–509,528–557`. -/
theorem stable_prefixLateRoomGrowth (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i)) :
    RawRoomGrowthOn T E' fun sign j α =>
      stableLabelPrefix X C A word sign j α ∧ stableInverseIndex A < j.val :=
  stable_prefixLateRoomGrowth_of_ball X C hC A word R' T seed E' hE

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
theorem stable_prefixWeightedRoomGrowth (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i)) :
    RawRoomGrowthOn T E' fun sign j α =>
      stableLabelPrefix X C A word sign j α ∧ j.val ≤ stableInverseIndex A :=
  stable_prefixWeightedRoomGrowth_of_bidisk X C hC A word R' T seed E' hE

/-- Raw growth of the present labels after the leading node on whole bands
below their sides: the bands after `σ(i)`, where the raw functions are
holomorphic, and the bands up to `σ(i)`, where the truncation weights enter.
Source: `07-regular.tex:449–509,528–557`. -/
theorem stable_prefixRoomGrowth (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i)) :
    RawRoomGrowthOn T E' (stableLabelPrefix X C A word) :=
  rawRoomGrowthOn_of_cover T E' (stable_prefixLateRoomGrowth X C hC A word R' T seed E' hT hE)
    (stable_prefixWeightedRoomGrowth X C hC A word R' T seed E' hT hE)
    (fun sign j α h => by
      by_cases hj : stableInverseIndex A < j.val
      · exact Or.inl ⟨h, hj⟩
      · exact Or.inr ⟨h, by omega⟩)

/-- Raw growth of the stable jet on whole bands below their sides, after any
requested independent derivatives, at one constant and threshold of the family:
the central labels up to the leading node, the present labels after it, and
the absent labels, whose raw functions vanish.
Source: `07-regular.tex:528–557`. -/
theorem stable_roomGrowth (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i)) :
    RawRoomGrowth T E' :=
  rawRoomGrowth_of_cover T E' (stable_centralRoomGrowth X C hC A word R' T seed E' hE)
    (stable_prefixRoomGrowth X C hC A word R' T seed E' hT hE)
    (stable_absentRoomGrowth X C hC A word R' T seed E' hE) (stableLabel_cover X C A word)

/-- Raw growth of the stable jet on whole bands, its improvement on the band's
own fringe, and safety of every column including the entering collars, after
any requested independent derivatives. Source: `07-regular.tex:528–557`. -/
theorem stable_eventualGrowth (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i)) :
    EventuallyInThreshold T fun K H =>
      (∀ i sign (j : Fin m) (α : Space j.val),
        (stableRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        ∀ word' ∈ (stableRequestPlan X C hC A word R').working.derivatives, ∀ z,
          z ∈ ((T.test i).geometry.room sign j).belowSide →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet word' z) ≤
            K * (((T.test i).geometry.determination sign j).scale j z).re +
              K * (T.test i).path.enteringExceptional j) ∧
      (∀ i sign (j : Fin m) (α : Space j.val),
        (stableRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        ∀ word' ∈ (stableRequestPlan X C hC A word R').working.derivatives, ∀ z,
          z ∈ ((T.test i).geometry.room sign j).fringe →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet word' z) ≤
            K * (((T.test i).geometry.determination sign j).scale j z).re) ∧
      ∀ i u, (T.test i).path.start < u → H.Ready (T.test i).path u →
        RawSafeColumn (E' i) H K u :=
  eventualGrowth_of_roomGrowth T E' (stable_roomGrowth X C hC A word R' T seed E' hT hE)

/-- Differentiated transitions of the stable jet, on both sides and with their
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
theorem stable_eventualTransitions (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (window : PacketFamilyCoverage T seed) :
    EventuallyInThreshold T fun K H =>
      ∀ t (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions),
        ∃ U : UniformTransition T E' t H K,
          U.truncation = (stableRequestPlan X C hC A word R').truncation t ht :=
  stable_eventualTransitions_of_cases X C hC A word R' T seed E' hT hE window

/-- Anti-Cauchy–Riemann sources of the stable jet: only the truncation weights
of bands `i < j ≤ σ(i)` change, with cost `U = e^{Re f_i}` (a permitted
cutoff cost at the dependent node `i`); neighbouring truncation orders differ
by `O(e^{-c U})` with each fixed derivative; raw factors, interpolation
derivatives and normalizations have logarithmic size `o(U)` there since
`Re Z_j + f_j = o(U)`. Bands up to `i` and from `σ(i)` on are holomorphic.
Source: `07-regular.tex:511–526,535–557`; `03-separation.tex:174–204`. -/
theorem stable_eventualSources (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (stableChartExtension A) (T.test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (window : PacketFamilyCoverage T seed) :
    EventuallyInThreshold T fun K H =>
      Nonempty (RawSourceBounds T E' H K (fun i sign r _ => chartNormalization_stable (E' i) sign r)) :=
  stable_sources_of_defect X C hC A word R' T seed E' hT hrooms hE window
    (stable_weightedDefect_bound X C hC A word R' T seed E' hT hrooms hE)

/-- Raw-label bounds of the stable jet on every controlled family of a stable
plan, for any chart re-evaluation, assembled at one constant and threshold,
with the plan's truncations. Source: `07-regular.tex:511–641`. -/
theorem stable_plannedRawBounds (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (stableChartExtension A) (T.test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (window : PacketFamilyCoverage T seed) :
    ∃ B : RawPacketBounds T E', (∀ t ht,
      (B.transition t ht).truncation = (stableRequestPlan X C hC A word R').truncation t ht) ∧ B.EveryColumn ∧
        ∀ i (z : ℂ), (T.test i).InWindow B.threshold z.re →
          (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z :=
  exists_rawPacketBounds_planned_everyColumn_with T E' (fun i sign r _ => chartNormalization_stable (E' i) sign r)
    (stableRequestPlan X C hC A word R').truncation
    (eventually_scale_large T) (stable_eventualGrowth X C hC A word R' T seed E' hT hE)
    (stable_eventualTransitions X C hC A word R' T seed E' hT hE window)
    (stable_eventualSources X C hC A word R' T seed E' hT hrooms hE window) _ window.event

/-- Raw-label bounds of the stable jet on every controlled family of a stable
plan, for any chart re-evaluation, assembled at one constant and threshold.
Source: `07-regular.tex:511–641`. -/
theorem stable_rawBounds (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (stableChartExtension A) (T.test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (window : PacketFamilyCoverage T seed) :
    ∃ B : RawPacketBounds T E', B.EveryColumn := by
  obtain ⟨B, _, hB, _⟩ := stable_plannedRawBounds X C hC A word R' T seed E' hT hrooms hE window
  exact ⟨B, hB⟩

/-- Differentiated bounds of the stable jet on a chart re-evaluation of every
controlled family of a stable plan, on that same family, with the plan's
truncations of the extracted tree and of the constant background trees and
every admissible column safe. Source: `07-regular.tex:511–641`;
`03-separation.tex:91–112`. -/
theorem stable_chartBounds (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (stableChartExtension A) (T.test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (window : PacketFamilyCoverage T seed) :
    ∃ D : DifferentiatedPacketBounds T E',
      (∀ t ht, (D.transition t ht).truncation =
        (stableRequestPlan X C hC A word R').truncation t ht) ∧
      (∀ l sign j t ht matchAt, (D.background_transition l sign j t ht matchAt).truncation =
        (stableRequestPlan X C hC A word R').backgroundTruncation l sign j t ht matchAt) ∧
      ∀ i u, (T.test i).path.start < u → D.threshold.Ready (T.test i).path u →
        SafeColumn (E' i) D.threshold D.constant u := by
  obtain ⟨B, hB, hEvery, covered⟩ := stable_plannedRawBounds X C hC A word R' T seed E' hT hrooms hE window
  obtain ⟨D, h1, h2, h3⟩ := exists_chartBounds_of_rawBounds (stableJet X C hC A word)
    (stableMap_nodes_pos A) T seed E' hE (stableRequestPlan_chart X C hC A word R')
    (stableRequestPlan_background_bounded X C hC A word R') B
    covered
    (stableRequestPlan X C hC A word R').backgroundTruncation
    (fun l sign j t _ _ => sourcePrefixTruncation_positive _ sign j 0 t.budget)
    (stableRequestPlan X C hC A word R').backgroundTruncation_terms
  exact ⟨D, fun t ht => (h1 t ht).trans (hB t ht), h2, h3 hEvery⟩

end RawBounds

/-- Label growth of the stable jet on every controlled family at constants
depending on the smaller request only: with explicit shift factors removed a
fixed coefficient is bounded on smaller argument disks, and remaining shifts
have modulus at most `exp(C Re Z_j)` on band `j`.
Source: `07-regular.tex:528–533,568–600`. -/
theorem exists_stableFamilyGrowth (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) :
    ∃ g : PacketRequest m n k b → ℝ,
      FamilyLabelGrowth (stableJet X C hC A word) (stableMap_nodes_pos A) g :=
  ⟨fun L => (stable_familyLabelGrowth X C hC A word L).choose,
    fun R ι Tf Ev L hEv hL => (stable_familyLabelGrowth X C hC A word L).choose_spec.2 R ι Tf Ev hEv hL⟩

/-- Up to the leading band the complex clock stays in the passage sector on
the far rooms of every chart-room test of a stable plan, at thresholds
depending on the request and the common geometry controls: on band `j ≤ i`
the flag scales at the test input are the scales of the band determination
(chart backgrounds), the clock is `A₀ Z_i (1 + Θ)`, side dominance of the
leading node, kept above the side within twice the minimal side width and
propagated to the lower bands, gives `Re q ≥ c Re Z_i` by the plan's side
weight, and `log |q| = o (Re Z_i)` by the retained buffer.
Source: `07-regular.tex:62–136,449–455`; `02-flags.tex:581–634`;
`04-calculus.tex:141–158`. -/
theorem stable_clock_sector (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) (M : ℝ) (p : ℕ) (ε : VanishingModulus) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b (stableRequestPlan X C hC A word R').working,
        ChartTestRooms (stableChartExtension A) T → T.geometry.constant ≤ M →
        T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, j.val ≤ (stableLeadNode A).val →
          z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          flagComplexClock (stableChartExtension A) (A.clockExpression 0) (stableChartData A).clock
            (T.input z) ∈ clockSector Φ.sectorThreshold Φ.sectorSlope := by
  obtain ⟨K₀, hK₀⟩ := StableChartData.exists_restrict_clock_bound (stableBaseChartData A)
    (stableChartRadius_pos A) ((Metric.ball_subset_ball (by linarith [stableChartRadius_pos A])).trans
      (ball_stableChartRadius A))
  refine stableClock_sector Φ A _ _ (stableRequestPlan X C hC A word R').working
    ((le_add_of_nonneg_right (stablePresentationSideWeight_nonneg A)).trans
      (stableRequestPlan_sideWeight X C hC A word R'))
    K₀ ?_ M p ε
  intro T sign j z hz
  exact hK₀ _ (fitPlanRoom_inside _ _ (isOpen_stablePlanRoom X C hC A word _)
    (germ_mem_stablePlanRoom X C hC A word _) ((T.room_ordinary_range hz).2)).1.1

/-- After the leading band the presentation point of the test input lies in
the presentation room on the far rooms of every chart-room test of a stable
plan: the early small arguments are set to zero, the later ones are actual
values, and `|Θ| < 1/4` because the ratios `Z_l / Z_i` and `h₀` are
strict-small at large gaps and clocks.
Source: `07-regular.tex:433–509`; `04-calculus.tex:141–158`. -/
theorem stable_presentation_coverage (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) (M : ℝ) (p : ℕ) (ε : VanishingModulus) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b (stableRequestPlan X C hC A word R').working,
        ChartTestRooms (stableChartExtension A) T → T.geometry.constant ≤ M →
        T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, (stableLeadNode A).val < j.val →
          z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          T.input z ∈ (stablePresentation X C word (stableChartData A) 0 0).extractDomain j.val := by
  have hball : Metric.ball (complexify b) (2 * stableChartRadius A) ⊆ (stableBaseChartData A).ordinaryDomain :=
    (Metric.ball_subset_ball (by linarith [stableChartRadius_pos A])).trans (ball_stableChartRadius A)
  obtain ⟨K₀, hK₀⟩ := StableChartData.exists_restrict_clock_bound (stableBaseChartData A)
    (stableChartRadius_pos A) hball
  obtain ⟨K₁, hK₁⟩ := exists_stableFactor_restrict_bound (stableBaseChartData A)
    (stableChartRadius_pos A) hball
  have hroom : ∀ (T : PacketTest F n b (stableRequestPlan X C hC A word R').working) sign (j : Fin m) z,
      z ∈ (T.geometry.room sign j).domain →
        T.ordinary.value z ∈ stablePlanRoom X C hC A word
          (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest.working :=
    fun T sign j z hz => fitPlanRoom_inside _ _ (isOpen_stablePlanRoom X C hC A word _)
      (germ_mem_stablePlanRoom X C hC A word _) ((T.room_ordinary_range hz).2)
  have hop : ∀ (T : PacketTest F n b (stableRequestPlan X C hC A word R').working) z,
      complexOrdinaryPart (T.input z) = T.ordinary.value z := fun T z => by
    funext l
    simp [complexOrdinaryPart, PacketTest.input]
  have hK₀' : ∀ w ∈ (stableChartData A).ordinaryDomain,
      ‖(stableChartData A).clock.value w‖ ≤ max K₀ 0 := fun w hw => (hK₀ w hw).trans (le_max_left _ _)
  have hδ : 0 < 1 / (4 * (1 + ∑ l, |stableRatioCoeff A l| + max K₀ 0)) := by
    positivity
  obtain ⟨H, hHc, hH⟩ := presentation_argument_small (stablePresentation X C word (stableChartData A) 0 0)
    (stableRequestPlan X C hC A word R').working K₁
    (fun T sign j z hz t => hK₁ _ (hroom T sign j z hz).1.1 t)
    (fun t h => ((le_stablePresentationSideWeight A t h).trans
      (le_add_of_nonneg_left (stablePlanSideWeight_nonneg A))).trans
        (stableRequestPlan_sideWeight X C hC A word R'))
    M p ε hδ
  refine ⟨H, hHc, fun T hT hM hb hp hε sign j z _ hz hR => ?_⟩
  refine stablePresentation_mem_extractDomain X C word (stableChartData A) j.val (K₀ := max K₀ 0) ?_ ?_
    (fun t ht => hH T hT hM hb hp hε sign j z hz hR t ht)
  · rw [hop]; exact (hroom T sign j z hz).1
  · rw [hop]; exact hK₀' _ (hroom T sign j z hz).1.1

/-- The rooms of sufficiently far chart-room tests of every stable plan lie in
the domains of the requested stable raw functions: the clock stays in the
passage sector up to band `i`, the bounded arguments and the ordinary room stay
in their boxes, and the dispersal's formulas are defined on the later bands.
Source: `07-regular.tex:62–136,433–509`; `04-calculus.tex:90–158`. -/
theorem stableJet_coverage (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) :
    ChartCoverage (stableJet X C hC A word) (stableMap_nodes_pos A) (stableRequestPlan X C hC A word) :=
  stableRawJet_coverage X C hC A word _ _ _ _
    (fun R' T sign j z hz => by
      have inside := fitPlanRoom_inside _ _ (isOpen_stablePlanRoom X C hC A word _)
        (germ_mem_stablePlanRoom X C hC A word _) (T.room_ordinary_range hz).2
      exact ⟨inside.1, inside.2.1⟩)
    (stable_clock_sector X C hC A word) (stable_presentation_coverage X C hC A word)

/-- The selected representatives use the original lifts and the
coverage threshold for this controlled family. The chart estimates
are applied to those representatives on the same tests.
Source: 03-separation.tex:91–147, 04-calculus.tex:46–77,95–158 and
07-regular.tex:511–641. -/
theorem stable_chartFamilyBounds (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) :
    ChartFamilyBounds (stableJet X C hC A word) (stableMap_nodes_pos A)
      (stableRequestPlan X C hC A word) := by
  intro R' ι T hT hrooms Ev hEv
  obtain ⟨H, expr, raw⟩ := stableJet_coverage X C hC A word R' T.commonBound
    (max T.bufferBound T.polylogBound) T.geometry_error
  obtain ⟨seed, lifts, _, window⟩ := exists_chartSeed_of_coverage
    (stableJet X C hC A word) (stableMap_nodes_pos A) T Ev H expr
    (fun i => raw (T.test i).errorFromStart (hrooms i) (T.geometry_bound i)
      ((T.buffer_bound i).trans (le_max_left _ _)) ((T.polylog_bound i).trans (le_max_right _ _))
      (T.errorFromStart_error_le i)) (stableRequestPlan_chart X C hC A word R')
    (stableJet_raw_domain_retag X C hC A word)
  choose E' hE _terminal using fun i => exists_chartReevaluation_with_terminalLift
    (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i) (seed i)
    (fun _ _ => Set.Subset.rfl) (fun _ t => ⟨t, rfl⟩) (fun _ _ _ => rfl)
  obtain ⟨D, _, _, _⟩ := stable_chartBounds X C hC A word R' T seed E' hT hrooms hE window
  exact ⟨E', ⟨D⟩, fun i => (hE i).lift.trans (lifts i),
    fun i => ⟨(hEv i).1, (hE i).backgroundRaw_jet⟩⟩

/-- Safe-column responses of the stable jet on every controlled family, keeping
its paths and anchors: the family narrowed to chart rooms beyond its coverage threshold, with the
chart packets and the truncation weights re-evaluated, the chart background packets bounded by
their jets on the plan rooms and the raw labels by `stable_rawBounds`.
Source: `07-regular.tex:511–641`. -/
theorem stable_anchoredResponses (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) :
    AnchoredSafeResponses (stableCore X C hC A word) (stableRequestPlan X C hC A word) :=
  anchoredSafeResponses_of_chartRooms (stableJet X C hC A word) (stableMap_nodes_pos A) (stableRequestPlan X C hC A word)
    (stableJet_coverage X C hC A word) (stableRequestPlan_chart X C hC A word)
    (stableRequestPlan_background_bounded X C hC A word)
    (fun R' _ T hT hrooms seed E' hE window => stable_rawBounds X C hC A word R' T seed E' hT hrooms hE window)
    (fun _ _ => rfl) (fun _ t => ⟨t, rfl⟩) (fun _ _ _ => rfl)

/-- Planned responses of the stable jet on every controlled family: the same
family re-evaluated as in `stable_anchoredResponses`, its transitions using the
plan's truncations of the extracted tree and of the constant background trees,
and its label growth at the family growth constants.
Source: `07-regular.tex:511–641`; `03-separation.tex:91–112`. -/
theorem stable_plannedResponses (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) :
    PlannedResponsesOn (stableCore X C hC A word) (stableRequestPlan X C hC A word)
      (fun _ _ T => ∀ i, ChartTestRooms (stableChartExtension A) (T.test i))
      (fun L => (exists_stableFamilyGrowth X C hC A word).choose L.shapeRep) :=
  plannedResponses_of_chart (stableJet X C hC A word) (stableMap_nodes_pos A) (stableRequestPlan X C hC A word) _
    (by
      intro R ι Tf hrooms
      obtain ⟨H, hH, hcov⟩ := stableJet_coverage X C hC A word R Tf.commonBound
        (max Tf.bufferBound Tf.polylogBound) Tf.geometry_error
      exact ⟨H, hH, fun i => hcov (Tf.test i).errorFromStart (hrooms i) (Tf.geometry_bound i)
        ((Tf.buffer_bound i).trans (le_max_left _ _))
        ((Tf.polylog_bound i).trans (le_max_right _ _)) (Tf.errorFromStart_error_le i)⟩) (stableRequestPlan_chart X C hC A word)
    (stableRequestPlan_background_bounded X C hC A word)
    (fun R' _ T hT hrooms seed E' hE window =>
      (stable_plannedRawBounds X C hC A word R' T seed E' hT hrooms hE window).imp (fun _ h => h.1))
    (exists_stableFamilyGrowth X C hC A word).choose_spec.shapeRep
    (fun _ _ => rfl) (fun _ t => ⟨t, rfl⟩) (fun _ _ _ => rfl)
    (stableJet_raw_domain_retag X C hC A word)
    (fun R' l sign j t _ _ => sourcePrefixTruncation_positive _ sign j 0 t.budget)

/-- The chart dispersal of the stable jet, from its column certificates on the frame overlays
(`stable_chartColumnStructure`, Stable/Dispersal/Pending/StableColumnCertificate.lean). -/
def stableChartDispersal (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (hcol : NumericalChartColumnStructure (stableJet X C hC A word) (stableMap_nodes_pos A)
      (stableRequestPlan X C hC A word)) :
    ChartDispersal A word (stableExtractedArray X C A word) (stableChartExtension A) where
  toFlagRawJet := stableJet X C hC A word
  nodes_pos := stableMap_nodes_pos A
  cutoff_values := fun _ _ _ => rfl
  cutoff_tags := fun _ t => ⟨t, rfl, fun _ => subset_rfl⟩
  plan := stableRequestPlan X C hC A word
  plan_joins := fun _ => rfl
  ordinary_room := stableRequestPlan_ordinary_room X C hC A word
  ordinary_chart := stableRequestPlan_chart X C hC A word
  ordinary_chart_closure := stableRequestPlan_closure X C hC A word
  coherenceOrder := 0
  coherence := packetCoherence_of_injective_lift _ (fun _ _ h => h) _
  plan_comparisons := fun _ => rfl
  plan_later := fun _ R' h => raisePlanTaylorOrder_later _ 1 (fitPlanRoom_later _ _ (isOpen_stablePlanRoom X C hC A word _)
    (germ_mem_stablePlanRoom X C hC A word _) h
    (buildInitialSourcePlan_laterExtension (stableCore X C hC A word) (R := R') h))
  plan_keeps := stableRequestPlan_keeps X C hC A word
  plan_fits := stableRequestPlan_fits X C hC A word
  plan_items := stableRequestPlan_items X C hC A word
  plan_held := stableRequestPlan_held X C hC A word
  planned := stable_plannedResponses X C hC A word
  chart_bounds := stable_chartFamilyBounds X C hC A word
  columnStructure := hcol
  growthBound := fun L => (exists_stableFamilyGrowth X C hC A word).choose L.shapeRep
  growthBound_sameShape := shapeRep_comp_sameShape _
  growth := FamilyLabelGrowth.growthFrom (exists_stableFamilyGrowth X C hC A word).choose_spec.shapeRep 0
  coverageBox := (stableChartExtension A).domain
  coverageBox_open := (stableChartExtension A).domain_open
  coverageBox_germ := (stableChartExtension A).ball_domain b (Metric.mem_ball_self (stableChartExtension A).radius_positive)
  plan_coverageBox := stableRequestPlan_chart X C hC A word
  family_coverage := by
    intro R ι Tf hrooms
    obtain ⟨H, hH, hcov⟩ := stableJet_coverage X C hC A word R Tf.commonBound
      (max Tf.bufferBound Tf.polylogBound) Tf.geometry_error
    exact ⟨H, hH, fun i => hcov (Tf.test i).errorFromStart (hrooms i) (Tf.geometry_bound i)
      ((Tf.buffer_bound i).trans (le_max_left _ _))
      ((Tf.polylog_bound i).trans (le_max_right _ _)) (Tf.errorFromStart_error_le i)⟩
  coverage := by
    intro R M p epsilon
    obtain ⟨H, hH, hcov⟩ := stableJet_coverage X C hC A word R M p epsilon
    refine ⟨H, hH, ?_⟩
    intro T hc hrooms
    rcases hc with ⟨_hbox, _hbackground, _him, _hjet, _hder, _hvert, _hfree,
      hM, hbuf, hpoly, herr, _href, _hord⟩
    exact hcov T.errorFromStart hrooms hM hbuf hpoly (T.errorFromStart_error_le _ herr)
  coverage_chart := stableJet_coverage_chart X C hC A word

#print axioms stableJet_coverage

end Hilbert16.OneRateLayers
