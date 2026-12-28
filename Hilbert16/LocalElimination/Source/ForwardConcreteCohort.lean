import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.LocalElimination.Source.ForwardCohortRoom
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.Source.MixedForwardRoom
import Hilbert16.LocalElimination.Source.PassiveRooms
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Dispersal
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.ColumnSweeps
import Hilbert16.MixedLayers.Weighted.Dispersal
import Hilbert16.MixedLayers.WeightedCompatible
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableColumnCertificate
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.RawPackets.CanonicalAdditiveDispersal
import Hilbert16.RawPackets.ChartDispersalPrimitiveIdentification
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ChartFrameCohortSource
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.Pending.ChartDispersalPrimitiveIdentificationTrace
/-! # Forward rooms of concrete chart dispersals -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.MixedLayers
open Hilbert16.OneRateLayers Hilbert16.RawPackets Hilbert16.PrimitiveRooms

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}

/-- One original dispersal supplies both forward coverage and the concrete
plan trace on each selected smaller frame. Before restriction, its
free room keeps the parent unit slice in passive coordinates.
Source: `03-separation.tex:78–112`, `04-calculus.tex:90–158,1107–1125`,
`05-elimination.tex:84–98,636–673`, `11-counting.tex:838–894`. -/
def ChartFramedWithForwardPlanSource (A : PrimitiveFlagMap model C) (word : List (Fin a))
    (array : PairedArray m n b) : Prop :=
  ∃ (E : FlagChartExtension C) (X : ChartDispersal A word array E),
    ConcreteChartDispersalOrigin X ∧
    (ForwardFreeSet F b C.freeDomain → ForwardFreeSet F b X.freeDomain) ∧
    PreservesSlice A X.freeDomain ∧ ChartFramedWithCohortPlanTrace X

/-- The concrete origin and restricted plans use the same dispersal. -/
theorem ChartFramedWithForwardPlanSource.concretePlan
    (h : ChartFramedWithForwardPlanSource A word array) : ChartFramedWithConcretePlanSource A word array := by
  obtain ⟨E, X, origin, _, _, trace⟩ := h
  exact ⟨E, X, origin, trace⟩

/-- The forward cohort takes the selected packet from the concrete plan trace. -/
theorem ChartFramedWithForwardPlanSource.forwardCohort
    (h : ChartFramedWithForwardPlanSource A word array) : ForwardFreeRoomCohort A word array := by
  obtain ⟨E, X, _, forward, _, trace⟩ := h
  refine ⟨E, X.freeDomain, X.freeDomain_open, X.reference_free, forward,
    fun E' inside V openV subset reference => ?_⟩
  obtain ⟨Q, arrayQ, transitions, labels, uses, ⟨plan⟩⟩ := trace E' inside V openV subset reference
  exact ⟨Q, arrayQ, transitions, labels, uses, plan.source⟩

/-- Primitive identification with identical arguments on the chart
preserves the original passive slices and all restricted plans.
Source: `04-calculus.tex:95–122,1107–1125`, `10-terminal.tex:1031–1043`. -/
theorem ChartFramedWithForwardPlanSource.reidentifyPrimitive
    {K1 : ScalarKernel a} {model1 : PrimitiveCertificate K1}
    (h : ChartFramedWithForwardPlanSource A word array)
    (A1 : PrimitiveFlagMap model1 C) (word1 : List (Fin a))
    (agreement : PrimitiveJetAgreement A word A1 word1)
    (arguments : Set.EqOn A1.arguments A.arguments C.domain) :
    ChartFramedWithForwardPlanSource A1 word1 array := by
  obtain ⟨E, X, origin, forward, room, trace⟩ := h
  have same : (X.reidentifyPrimitive A1 word1 agreement).freeDomain = X.freeDomain :=
    (X.reidentifyPrimitiveData A1 word1 agreement).freeDomain
  refine ⟨E, X.reidentifyPrimitive A1 word1 agreement,
    .primitiveIdentification X origin A1 word1 agreement, ?_, ?_,
    X.reidentifyPrimitive_cohortPlanTrace A1 word1 agreement trace⟩
  · rwa [same]
  rw [same]
  intro l old keep parent
  refine room old ?_ parent
  intro t ht u hu v hv eq
  have inside (x) (hx : x ∈ C.freeDomain) : Fin.append t x ∈ C.domain :=
    ⟨by simpa only [Fin.append_left] using ht, by simpa only [Fin.append_right] using hx⟩
  exact (arguments (inside u hu)).symm.trans ((keep t ht u hu v hv eq).trans (arguments (inside v hv)))

/-- The layer dispersal retains the entire free domain and its concrete trace.
Source: 07-regular.tex:433–641; 04-calculus.tex:90–158. -/
theorem layer_forwardPlanSource {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    (X : LayerChargeDescription Φ) (certificate : LayerCertificate K S)
    (compatible : B.Compatible certificate)
    (A : PrimitiveFlagMap (.layer S certificate) C) (word : List (Fin a)) :
    ChartFramedWithForwardPlanSource A word (layerExtractedArray X certificate A word) :=
  ⟨_, _, .layer X certificate compatible A word, id, fun {_} _ _ slice => slice,
    layer_chartFramed_with_cohortPlanTrace X certificate compatible A word⟩

/-- The stable dispersal retains the entire free domain and its concrete trace.
Source: 07-regular.tex:433–641; 04-calculus.tex:90–158. -/
theorem stable_forwardPlanSource {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    (X : StableChargeDescription Φ) (certificate : StableCertificate K S)
    (compatible : B.Compatible certificate)
    (A : PrimitiveFlagMap (.stable S certificate) C) (word : List (Fin a)) :
    ChartFramedWithForwardPlanSource A word (stableExtractedArray X certificate A word) :=
  ⟨_, _, .stable X certificate compatible A word, id, fun {_} _ _ slice => slice,
    stable_chartFramed_with_cohortPlanTrace X certificate compatible A word⟩

/-- The comparable chart uses the actual passage and its restricted
ordinary domain. Source: `08-mixed.tex:209–305`, `04-calculus.tex:1107–1125`. -/
theorem charge_forwardPlanSource {S : MixedSpec} {certificate : MixedCertificate K S}
    {G : MixedTreeCoefficients S} {c₀ : ℝ} {A : PrimitiveFlagMap (.mixed S certificate) C}
    (X : MixedChargeChart G c₀ word A) (compatible : (mixedTreeSize G).Compatible certificate) :
    ChartFramedWithForwardPlanSource A word X.array :=
  ⟨_, _, .charge X compatible, chargeMixed_forwardFreeSet X,
    fun {_} _ keep parent => comparable_slice X.passage (X.baseData.restrict X.radius X.radius_pos)
      keep X.reference parent,
    charge_chartFramed_with_cohortPlanTrace X⟩

/-- Use the slice of the selected fast or small passage before
choosing the common domain. Source: `08-mixed.tex:1138–1225`,
`04-calculus.tex:1107–1125`. -/
theorem weighted_forwardPlanSource {S : MixedSpec} {certificate : MixedCertificate K S}
    {A : PrimitiveFlagMap (.mixed S certificate) C} (X : MixedWeightedChart word A)
    (compatible : MixedWeightedCompatible A) (sweeps : X.ColumnSweeps) (room : PreservesSlice A X.freeDomain)
    (forward : ForwardFreeSet F b C.freeDomain → ForwardFreeSet F b X.freeDomain) :
    ChartFramedWithForwardPlanSource A word X.array :=
  ⟨_, _, .weighted X compatible sweeps, forward, room, weighted_chartFramed_with_cohortPlanTrace X⟩

/-- The canonical additive dispersal retains the full parent free domain on
its original plan trace. Source: 06-additive.tex:1209–1748; 04-calculus.tex:90–158. -/
theorem canonicalAdditive_forwardPlanSource
    (hmodel : AdditiveA.IsAdditiveModel model) (X : AdditiveA.AdditiveChargeData K model)
    (A : PrimitiveFlagMap model C) (word : List (Fin a)) :
    ChartFramedWithForwardPlanSource A word (AdditiveA.additiveATerminalArray X.terminal A word) :=
  ⟨_, canonicalAdditiveChartDispersal hmodel X A word, .additive hmodel X A word, id, fun {_} _ _ slice => slice,
    canonicalAdditive_chartFramed_with_cohortPlanTrace hmodel X A word⟩

#print axioms canonicalAdditive_forwardPlanSource
#print axioms ChartFramedWithForwardPlanSource.forwardCohort
#print axioms ChartFramedWithForwardPlanSource.reidentifyPrimitive
#print axioms layer_forwardPlanSource
#print axioms stable_forwardPlanSource
#print axioms charge_forwardPlanSource
#print axioms weighted_forwardPlanSource

end Hilbert16.LocalElimination
