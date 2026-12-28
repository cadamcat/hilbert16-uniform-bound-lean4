import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
/-!
# Estimates of the prefix data of an additive charge dispersal

The raw jet and the plans of an additive dispersal are fixed by the charge data up
to its prefix data: the raw functions after the root, the cutoff rules and the
plan rooms and side weights. The dispersal needs, on every controlled family of a
plan covering its comparisons and for every chart re-evaluation, raw growth of the
requested non-root occurrences on their admitted domains, the differentiated transitions with the
plan's truncations and the anti-Cauchy–Riemann sources of the truncation weights;
and, for all families at once, label growth at constants depending on the smaller
request and the coverage of far rooms.

Source: `06-additive.tex:1209–1434` (dispersal and retirement), `:1436–1587`
(source precision), `:1588–1748` (uniformity); `07-regular.tex:449–641` (the
one-clock pattern).
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The raw jet of an additive primitive on the atlas chart with given prefix data. -/
abbrev additivePrefixJet (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (pd : AdditivePrefixData F n b) :
    FlagRawJet G word (additiveATerminalArray X.terminal G word) (additiveChartExtension G) :=
  additiveRawJet hmodel X G word (additiveChartData G) pd

/-- The request plans of an additive primitive on the atlas chart with given prefix data. -/
abbrev additivePrefixPlan (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (pd : AdditivePrefixData F n b) :
    ∀ R' : PacketRequest m n k b, PlannedPacketRequest
      ((additivePrefixJet hmodel X G word pd).toCore (additiveMap_nodes_pos hmodel G)) R' :=
  additiveRequestPlan hmodel X G word (additiveChartData G) pd

/-- Present labels after the root: their raw functions are those of the prefix data. -/
def additiveLabelPresent (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (pd : AdditivePrefixData F n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) : Prop :=
  j.val ≠ 0 ∧ ¬ labelAbsent_local (additiveTree X G word pd) sign ⟨j.castSucc, α⟩

/-- The estimates of the prefix data of an additive dispersal.

* The cutoff rules are global chart functions: defined on the ordinary chart
  preimage, with a representative for every lift and one value.
* `roomGrowth`, `transitions`, `sources` hold on every controlled family of a plan that
  covers its comparisons and whose tests carry the chart rooms (`ChartTestRooms`: capped
  upper ends, bounded side widths, controlled buffer powers; `02-flags.tex:581–634`,
  `04-calculus.tex:455–492`), for every chart re-evaluation.
* `roomGrowth`: requested non-root labels and owned main uses grow at most like
  `exp (C Re Z_j)` on the admitted domains below their sides (`07-regular.tex:528–557`; for the additive jet the
  fringe expansions of the charge data, `06-additive.tex:1209–1300`).
* `transitions`: at the outer leading fringe `i` the actual jet against the finite
  charge expansion with the optimal `Q⁻¹` order and frozen outer anchor (remainder
  `C (|Q|^C |P|^{K+1} + e^{-c|Q|})`); later fringes by first-index Taylor
  remainders; the retirements at `p₀ = min (l, r)` (anchor), `s = σ(i)` (optimal
  `Q⁻¹` order) and `σ(l)` (optimal `q⁻¹` order), each paying its budget on its
  owning fringe (`06-additive.tex:1300–1434`).
* `sources`: only the truncation weights of the bands between the leading node of
  a clock and the first index of its inverse change, with permitted cutoff costs
  (`06-additive.tex:1436–1587`; `03-separation.tex:174–204`).
* `growth`, `coverage`: label growth at constants of the smaller request, and far
  rooms of chart-room tests inside the requested raw domains
  (`06-additive.tex:1588–1748`; `04-calculus.tex:90–158,288–304`).
* `coverage_chart`: the same coverage for the chart-room tests of every request inside a given
  one, with rooms in one fixed box that fit the request and above a side-weight floor chosen per
  request (`04-calculus.tex:46–50,128–132`; `03-separation.tex:91–98`).
* `prefix_room_keeps`: the prefix room of a later request whose room lies inside a planned room and
  fits it there contains the room of the later request (`03-separation.tex:91–112,1146–1162`;
  `04-calculus.tex:73–77`). -/
structure AdditivePrefixEstimates (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (pd : AdditivePrefixData F n b) : Prop where
  cutoff_domain : ∀ c r, (pd.cutoff c).domain r =
    {x | complexOrdinaryPart x ∈ (additiveChartExtension G).domain}
  cutoff_tag : ∀ c (t : FlagLift F), ∃ r, (pd.cutoff c).tag r = t
  cutoff_value : ∀ c r s, (pd.cutoff c).value r = (pd.cutoff c).value s
  /-- The closed prefix room lies in the domain of the chart backgrounds.
  Source: 04-calculus.tex:46–53; 06-additive.tex:1209–1434. -/
  room_closure : ∀ W : PacketRequest m n k b, closure (pd.room W) ⊆ (additiveChartExtension G).domain
  /-- A covered raw point has a representative at every flag lift.
  Source: `03-separation.tex:62–76`; `06-additive.tex:1209–1434`. -/
  raw_domain_retag : ∀ sign (α : PacketLabel m)
    (r : ((additivePrefixJet hmodel X G word pd).raw sign α).Representative)
    (t : FlagLift F) x,
    x ∈ ((additivePrefixJet hmodel X G word pd).raw sign α).domain r →
    ∃ s, ((additivePrefixJet hmodel X G word pd).raw sign α).tag s = t ∧
      x ∈ ((additivePrefixJet hmodel X G word pd).raw sign α).domain s
  roomGrowth : ∀ (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (additivePrefixPlan hmodel X G word pd R').working ι)
    (seed E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word pd).toCore (additiveMap_nodes_pos hmodel G)) (T.test i)),
    T.Covers (additivePrefixPlan hmodel X G word pd R').comparisons →
    (∀ i, ChartTestRooms (additiveChartExtension G) (T.test i)) →
    (∀ i, ChartReevaluation (additivePrefixJet hmodel X G word pd) (additiveMap_nodes_pos hmodel G)
      (T.test i) (seed i) (E' i)) →
    RawRoomGrowthOn T E' (additiveLabelPresent X G word pd)
  /-- The selected family covers the main and terminal occurrences of
  the transition on their admitted fringes.
  Source: 03-separation.tex:91–147, 04-calculus.tex:95–158 and 06-additive.tex:1300–1365. -/
  transitions : ∀ (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (additivePrefixPlan hmodel X G word pd R').working ι)
    (seed E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word pd).toCore (additiveMap_nodes_pos hmodel G)) (T.test i)),
    T.Covers (additivePrefixPlan hmodel X G word pd R').comparisons →
    (∀ i, ChartTestRooms (additiveChartExtension G) (T.test i)) →
    (∀ i, ChartReevaluation (additivePrefixJet hmodel X G word pd) (additiveMap_nodes_pos hmodel G)
      (T.test i) (seed i) (E' i)) →
    PacketFamilyCoverage T seed →
    EventuallyInThreshold T fun K H =>
      ∀ t (ht : t ∈ (additivePrefixPlan hmodel X G word pd R').working.transitions),
        ∃ U : UniformTransition T E' t H K,
          U.truncation = (additivePrefixPlan hmodel X G word pd R').truncation t ht
  /-- The same representatives are used for their source terms at the
  covered points of the working band.
  Source: 03-separation.tex:91–147,174–205 and 04-calculus.tex:95–158. -/
  sources : ∀ (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (additivePrefixPlan hmodel X G word pd R').working ι)
    (seed E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word pd).toCore (additiveMap_nodes_pos hmodel G)) (T.test i)),
    T.Covers (additivePrefixPlan hmodel X G word pd R').comparisons →
    (∀ i, ChartTestRooms (additiveChartExtension G) (T.test i)) →
    (∀ i, ChartReevaluation (additivePrefixJet hmodel X G word pd) (additiveMap_nodes_pos hmodel G)
      (T.test i) (seed i) (E' i)) →
    PacketFamilyCoverage T seed →
    EventuallyInThreshold T fun K H =>
      Nonempty (RawSourceBounds T E' H K (fun i sign r _ => chartNormalization (E' i) sign r))
  growth : ∃ g : PacketRequest m n k b → ℝ,
    FamilyLabelGrowth (additivePrefixJet hmodel X G word pd) (additiveMap_nodes_pos hmodel G) g
  coverage : ChartCoverage (additivePrefixJet hmodel X G word pd) (additiveMap_nodes_pos hmodel G)
    (additivePrefixPlan hmodel X G word pd)
  /-- Coverage on every request inside a given one, with rooms in one fixed box that fit the
  request and above a side-weight floor chosen per request (`ChartCoverageAll`). -/
  coverage_chart : ChartCoverageAll (additivePrefixJet hmodel X G word pd)
    (additiveMap_nodes_pos hmodel G)
  /-- Column certificates on the frame overlays of the plans (`NumericalChartColumnStructure`): on every
  controlled family of a request refined by a planned one, weakened to the frame overlay, every ready
  column after the common start safe with bounds carrying their cross control; the raw bounds of
  `roomGrowth`, `transitions` and `sources` on those families, as for the layer jet
  (`layer_chartColumnStructure`). Source: `06-additive.tex:1209–1748`; `03-separation.tex:91–112,149–204`;
  `04-calculus.tex:90–158,245–313`. -/
  columnStructure : NumericalChartColumnStructure (additivePrefixJet hmodel X G word pd)
    (additiveMap_nodes_pos hmodel G) (additivePrefixPlan hmodel X G word pd)
  /-- The prefix room of a later request whose room lies inside a planned room and fits it there
  contains the room of the later request: the prefix data may narrow the ordinary box per request,
  but not below such a room. Source: `03-separation.tex:91–112,1146–1162`;
  `04-calculus.tex:73–77`; `06-additive.tex:1209–1434`. -/
  prefix_room_keeps : ∀ (R₀ R' : PacketRequest m n k b),
    LaterRequestExtension (additivePrefixPlan hmodel X G word pd R₀).working R' →
    R'.ordinary.larger ⊆
      (additivePrefixPlan hmodel X G word pd R₀).working.ordinary.larger →
    OrdinaryRoomFits
      ((additivePrefixJet hmodel X G word pd).toCore
        (additiveMap_nodes_pos hmodel G))
      ((additivePrefixPlan hmodel X G word pd R₀).working.withRoom R'.ordinary) R' →
    R'.ordinary.larger ⊆
      pd.room (buildInitialPlan_local
        ((additivePrefixJet hmodel X G word pd).toCore
          (additiveMap_nodes_pos hmodel G)) R').working

end Hilbert16.AdditiveA
