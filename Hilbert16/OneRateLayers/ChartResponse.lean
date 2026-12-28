import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.NumericalRawSourceLoss
/-!
# Responses on the same controlled family

For a primitive on a flag chart the controlled family itself carries the
estimates: the response keeps every test, its paths, anchors and angular
geometry, and only re-evaluates the chart background packets and the cutoff
rules on the whole ordinary chart preimage of each test. The background
packets of a chart are constant and holomorphic, so all their bounds,
transitions and sources follow from bounded jets; the primitive supplies the
bounds of its raw labels.

Source: `03-separation.tex:91–205`; `04-calculus.tex:90–158`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- A response on the same family: re-evaluated functions with the old lifts,
the old cutoff jets on common domains, full differentiated bounds and every
admissible column safe. -/
structure SameFamilyResponse {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (core : PacketCore Tag F n b) {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation core (T.test i)) where
  evaluation : ∀ i, PacketEvaluation core (T.test i)
  bounds : DifferentiatedPacketBounds T evaluation
  lifts : ∀ i sign j, (evaluation i).lift sign j = (E i).lift sign j
  cutoff_overlap : ∀ i c word z, z ∈ (evaluation i).cutoffDomain c → z ∈ (E i).cutoffDomain c →
    ((evaluation i).cutoff c).jet word z = ((E i).cutoff c).jet word z
  safe : ∀ i u, (T.test i).path.start < u → bounds.threshold.Ready (T.test i).path u →
    SafeColumn (evaluation i) bounds.threshold bounds.constant u

/-- The raw-label part of a safe column: growth and entering-collar growth of
the requested raw labels on their actual domains.
Source: 03-separation.tex:91–147,149–172 and 04-calculus.tex:46–77,95–158. -/
structure RawSafeColumn {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (H : RateThreshold m) (K u : ℝ) : Prop where
  growth : ∀ sign (j : Fin m) (α : Space j.val), R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
    ∀ word ∈ R.derivatives, ∀ z, z ∈ (T.geometry.room sign j).belowSide →
      z ∈ E.domain sign ⟨j.castSucc, α⟩ → z.re = u →
      H.Ready T.path z.re →
      logPlusNorm ((E.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * ((T.geometry.determination sign j).scale j z).re
  entering : ∀ sign (j : Fin m) (h : 0 < j.val) (α : Space j.val),
    R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
    T.path.scale j u / Real.rpow (T.path.referenceLog j u) (T.geometry.sidePower + 3) <
      T.path.enteringExceptional j →
    ∀ word ∈ R.derivatives, ∀ z,
      z ∈ (T.geometry.room sign ⟨j.val - 1, by omega⟩).collar →
      z ∈ (T.geometry.room sign j).domain → z ∈ E.domain sign ⟨j.castSucc, α⟩ →
      H.Ready T.path z.re →
      |T.path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
        T.path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
          R.collarWindowConstant * Real.log (2 + T.path.enteringExceptional j) →
      logPlusNorm ((E.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * ((T.geometry.determination sign j).scale j z).re

/-- Safety restricted to the requested labels satisfying a predicate, including their
entering-collar windows. Source: `08-mixed.tex:607–644`. -/
structure RawSafeColumnOn {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (H : RateThreshold m) (K : ℝ)
    (P : Bool → (j : Fin m) → Space j.val → Prop) (u : ℝ) : Prop where
  growth : ∀ sign (j : Fin m) (α : Space j.val), R.RequestedMainLabel sign ⟨j.castSucc, α⟩ → P sign j α →
    ∀ word ∈ R.derivatives, ∀ z, z ∈ (T.geometry.room sign j).belowSide →
      z ∈ E.domain sign ⟨j.castSucc, α⟩ → z.re = u →
      H.Ready T.path z.re →
      logPlusNorm ((E.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * ((T.geometry.determination sign j).scale j z).re
  entering : ∀ sign (j : Fin m) (h : 0 < j.val) (α : Space j.val),
    R.RequestedMainLabel sign ⟨j.castSucc, α⟩ → P sign j α →
    T.path.scale j u / Real.rpow (T.path.referenceLog j u) (T.geometry.sidePower + 3) <
      T.path.enteringExceptional j →
    ∀ word ∈ R.derivatives, ∀ z,
      z ∈ (T.geometry.room sign ⟨j.val - 1, by omega⟩).collar →
      z ∈ (T.geometry.room sign j).domain → z ∈ E.domain sign ⟨j.castSucc, α⟩ →
      H.Ready T.path z.re →
      |T.path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
        T.path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
          R.collarWindowConstant * Real.log (2 + T.path.enteringExceptional j) →
      logPlusNorm ((E.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * ((T.geometry.determination sign j).scale j z).re

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- A re-evaluation of a chart core along one test: the seed's lifts and raw
evaluations, the background packets and the cutoff rules evaluated by their
global formulas on the ordinary chart preimage, and the seed's cutoff jets on
common domains. -/
structure ChartReevaluation (J : FlagRawJet A word array E) (hm : 0 < m) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (seed E' : PacketEvaluation (J.toCore hm) T) : Prop where
  lift : E'.lift = seed.lift
  domain : E'.domain = seed.domain
  raw_jet : ∀ sign α word z, z ∈ seed.domain sign α →
    (E'.raw sign α).jet word z = (seed.raw sign α).jet word z
  background_jet : ∀ sign j l word z, z ∈ chartPreimage T E.domain →
    (E'.background sign j l).jet word z =
      complexIndependentJet word (fun x => E.background (complexOrdinaryPart x) l) (T.input z)
  backgroundRaw_domain : ∀ l sign α, chartPreimage T E.domain ⊆ E'.backgroundRawDomain l sign α
  backgroundRaw_jet : ∀ l sign α word z, z ∈ chartPreimage T E.domain →
    (E'.backgroundRaw l sign α).jet word z =
      complexIndependentJet word ((flagBackgroundRaw E l α).value none) (T.input z)
  cutoff_domain : ∀ c, chartPreimage T E.domain ⊆ E'.cutoffDomain c
  cutoff_jet : ∀ c (r : (J.cutoff c).Representative) word z, z ∈ chartPreimage T E.domain →
    (E'.cutoff c).jet word z = complexIndependentJet word ((J.cutoff c).value r) (T.input z)
  cutoff_overlap : ∀ c word z, z ∈ E'.cutoffDomain c → z ∈ seed.cutoffDomain c →
    (E'.cutoff c).jet word z = (seed.cutoff c).jet word z

/-- Raw-label bounds of a primitive on a controlled family: one constant and
threshold, raw growth, side growth and raw safe columns, differentiated
transitions, normalization formulas, cutoff sources of the raw labels with
their costs and every fixed loss at those sources. The scales of the band are
at least one below its side and on the entering collar beyond the threshold. Safe windows are asked after
the common start of the rooms, as in `UniformPacketBounds.safe_columns`: no room meets a column at or
before it. Source: `03-separation.tex:91–205`; `04-calculus.tex:90–158`; `02-flags.tex:852–858`. -/
structure RawPacketBounds {Tag : Type} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} (T : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (T.test i)) where
  constant : ℝ
  constant_positive : 0 < constant
  threshold : RateThreshold m
  threshold_expressions : ∀ e ∈ threshold.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1
  comparisons_diverge : ∀ i e, e ∈ threshold.comparisons →
    Tendsto (e.1.eval (T.test i).path) atTop atTop
  scale_large : ∀ i sign (j : Fin m) z, z ∈ ((T.test i).geometry.room sign j).belowSide →
    threshold.Ready (T.test i).path z.re →
      1 ≤ (((T.test i).geometry.determination sign j).scale j z).re
  scale_large_entering : ∀ i sign (j : Fin m) (h : 0 < j.val) z,
    z ∈ ((T.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar →
    z ∈ ((T.test i).geometry.room sign j).domain → threshold.Ready (T.test i).path z.re →
      1 ≤ (((T.test i).geometry.determination sign j).scale j z).re
  /-- Growth on the band where the label is evaluated.
  Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–158. -/
  raw_growth : ∀ i sign (j : Fin m) (α : Space j.val),
    R.RequestedMainLabel sign ⟨j.castSucc, α⟩ → ∀ word ∈ R.derivatives, ∀ z,
      z ∈ ((T.test i).geometry.room sign j).belowSide →
        z ∈ (E i).domain sign ⟨j.castSucc, α⟩ → threshold.Ready (T.test i).path z.re →
      logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        constant * (((T.test i).geometry.determination sign j).scale j z).re +
          constant * (T.test i).path.enteringExceptional j
  /-- The improved estimate on the same label’s fringe.
  Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–158. -/
  side_growth : ∀ i sign (j : Fin m) (α : Space j.val),
    R.RequestedMainLabel sign ⟨j.castSucc, α⟩ → ∀ word ∈ R.derivatives, ∀ z,
      z ∈ ((T.test i).geometry.room sign j).fringe →
        z ∈ (E i).domain sign ⟨j.castSucc, α⟩ → threshold.Ready (T.test i).path z.re →
      logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        constant * (((T.test i).geometry.determination sign j).scale j z).re
  raw_safe : ∀ i a, (T.test i).geometry.commonStart < a →
    (∀ u ∈ Set.Icc a (a + R.safeIntervalLength), threshold.Ready (T.test i).path u) →
    ∃ u ∈ Set.Icc a (a + R.safeIntervalLength), RawSafeColumn (E i) threshold constant u
  transition : ∀ t ∈ R.transitions, UniformTransition T E t threshold constant
  normalization : ∀ i sign r, r ∈ R.normalizations →
    FormulaEvaluation (E i) (PacketFormula.normalization sign r.band r.exponent)
      ((T.test i).geometry.room sign r.band).domain
  sourceCount : ℕ
  sourcePrecision : ℝ
  sourcePrecision_positive : 0 < sourcePrecision
  sources : ∀ i sign (j : Fin m) (α : Space j.val), R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
    ∀ word ∈ R.derivatives, ∀ direction,
      SourceDecomposition (E i) sign j (.raw sign ⟨j.castSucc, α⟩) word direction threshold
  source_cutoff : ∀ i sign j α hα word hw direction q,
    ((sources i sign j α hα word hw direction).source q).mechanism.joinIndex = none
  source_count : ∀ i sign j α hα word hw direction,
    (sources i sign j α hα word hw direction).count ≤ sourceCount
  source_precision : ∀ i sign j α hα word hw direction q,
    sourcePrecision ≤ ((sources i sign j α hα word hw direction).source q).precision
  source_prefactor : ∀ i sign j α hα word hw direction q,
    ((sources i sign j α hα word hw direction).source q).prefactor ≤ constant
  source_cost_lower : ∀ i sign j α hα word hw direction q,
    sourcePrecision ≤ ((sources i sign j α hα word hw direction).source q).costLower
  /-- Numerical loss tails of the same sources, preserving the baseline comparisons.
  Source: `07-regular.tex:518–529,570–611`; `04-calculus.tex:455–489`. -/
  sourceLossEvent : ∀ epsilon : ℝ, 0 < epsilon →
    EventuallyInFamilyThreshold T (fun L H' => 0 ≤ L ∧
      ((∀ e ∈ threshold.comparisons, e ∈ H'.comparisons) →
        NumericalRawSourceLossBounds T E threshold sources normalization epsilon L H'))


/-- Every admissible column is raw-safe at the bounds' own constant and
threshold: the one-rate improvement. Source: `07-regular.tex:528–531`. -/
def RawPacketBounds.EveryColumn {Tag : Type} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (T.test i)} (B : RawPacketBounds T E) : Prop :=
  ∀ i u, (T.test i).path.start < u → B.threshold.Ready (T.test i).path u →
    RawSafeColumn (E i) B.threshold B.constant u

/-- A family property that holds from one constant and one numerical
threshold on: for every larger constant and every threshold retaining the
given comparisons, whose expressions are comparisons of the family. -/
abbrev EventuallyInThreshold {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (P : ℝ → RateThreshold m → Prop) : Prop :=
  EventuallyInFamilyThreshold T P

/-- The raw-label sources of a primitive on a controlled family at a given
threshold and constant, with their costs and the fixed losses at them.
Source: `03-separation.tex:174–205`. -/
structure RawSourceBounds {Tag : Type} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} (T : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (T.test i))
    (H : RateThreshold m) (K : ℝ)
    (norm : ∀ i sign r, r ∈ R.normalizations →
      FormulaEvaluation (E i) (PacketFormula.normalization sign r.band r.exponent)
        ((T.test i).geometry.room sign r.band).domain) where
  sourceCount : ℕ
  sourcePrecision : ℝ
  sourcePrecision_positive : 0 < sourcePrecision
  sources : ∀ i sign (j : Fin m) (α : Space j.val), R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
    ∀ word ∈ R.derivatives, ∀ direction,
      SourceDecomposition (E i) sign j (.raw sign ⟨j.castSucc, α⟩) word direction H
  source_cutoff : ∀ i sign j α hα word hw direction q,
    ((sources i sign j α hα word hw direction).source q).mechanism.joinIndex = none
  source_count : ∀ i sign j α hα word hw direction,
    (sources i sign j α hα word hw direction).count ≤ sourceCount
  source_precision : ∀ i sign j α hα word hw direction q,
    sourcePrecision ≤ ((sources i sign j α hα word hw direction).source q).precision
  source_prefactor : ∀ i sign j α hα word hw direction q,
    ((sources i sign j α hα word hw direction).source q).prefactor ≤ K
  source_cost_lower : ∀ i sign j α hα word hw direction q,
    sourcePrecision ≤ ((sources i sign j α hα word hw direction).source q).costLower
  /-- Numerical loss tails of the same sources, preserving the baseline comparisons.
  Source: `07-regular.tex:518–529,570–611`; `04-calculus.tex:455–489`. -/
  sourceLossEvent : ∀ epsilon : ℝ, 0 < epsilon →
    EventuallyInFamilyThreshold T (fun L H' => 0 ≤ L ∧
      ((∀ e ∈ H.comparisons, e ∈ H'.comparisons) →
        NumericalRawSourceLossBounds T E H sources norm epsilon L H'))


/-- Raw growth on whole bands: one constant and one threshold of the family's
comparisons bound the requested raw jets of every test on its band below the
side by the band's own current real part. Below the side that real part has
the inward polynomial buffer `e^{L_j}/(C L_j^{s+1})` with `s ≤ 4`, uniformly on
the family. Source:
`07-regular.tex:528–533` (raw growth on the whole band with no `D_{j-1}`
term; every admissible column is safe, including the entering collars). -/
def RawRoomGrowth {Tag : Type} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (T.test i)) : Prop :=
  ∃ (K₀ : ℝ) (H₀ : RateThreshold m), 0 ≤ K₀ ∧
    (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
    ∀ i sign (j : Fin m) (α : Space j.val), R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      ∀ word ∈ R.derivatives, ∀ z, z ∈ ((T.test i).geometry.room sign j).belowSide →
        z ∈ (E i).domain sign ⟨j.castSucc, α⟩ →
        H₀.Ready (T.test i).path z.re →
        logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
          K₀ * (((T.test i).geometry.determination sign j).scale j z).re

/-- Raw growth on whole bands for the requested labels satisfying a given
property, where those labels are evaluated. One constant and one threshold
of the family's comparisons suffice. Source: 03-separation.tex:91–147 and
04-calculus.tex:46–77,95–158. -/
def RawRoomGrowthOn {Tag : Type} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (T.test i))
    (P : Bool → (j : Fin m) → Space j.val → Prop) : Prop :=
  ∃ (K₀ : ℝ) (H₀ : RateThreshold m), 0 ≤ K₀ ∧
    (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
    ∀ i sign (j : Fin m) (α : Space j.val), R.RequestedMainLabel sign ⟨j.castSucc, α⟩ → P sign j α →
      ∀ word ∈ R.derivatives, ∀ z, z ∈ ((T.test i).geometry.room sign j).belowSide →
        z ∈ (E i).domain sign ⟨j.castSucc, α⟩ →
        H₀.Ready (T.test i).path z.re →
        logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
          K₀ * (((T.test i).geometry.determination sign j).scale j z).re

/-- Permitted raw growth with entering-exceptional loss, on a set of labels.
Source: `08-mixed.tex:607–610`. -/
def RawBandBoundOn {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (T.test i))
    (P : Bool → (j : Fin m) → Space j.val → Prop) (K : ℝ) (H : RateThreshold m) : Prop :=
  ∀ i sign (j : Fin m) (α : Space j.val), R.RequestedMainLabel sign ⟨j.castSucc, α⟩ → P sign j α →
    ∀ word ∈ R.derivatives, ∀ z, z ∈ ((T.test i).geometry.room sign j).belowSide →
        z ∈ (E i).domain sign ⟨j.castSucc, α⟩ →
      H.Ready (T.test i).path z.re →
      logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * (((T.test i).geometry.determination sign j).scale j z).re +
          K * (T.test i).path.enteringExceptional j

/-- Improved fringe growth for a set of requested labels.
Source: `08-mixed.tex:611–613`. -/
def RawFringeBoundOn {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (T.test i))
    (P : Bool → (j : Fin m) → Space j.val → Prop) (K : ℝ) (H : RateThreshold m) : Prop :=
  ∀ i sign (j : Fin m) (α : Space j.val), R.RequestedMainLabel sign ⟨j.castSucc, α⟩ → P sign j α →
    ∀ word ∈ R.derivatives, ∀ z, z ∈ ((T.test i).geometry.room sign j).fringe →
        z ∈ (E i).domain sign ⟨j.castSucc, α⟩ →
      H.Ready (T.test i).path z.re →
      logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * (((T.test i).geometry.determination sign j).scale j z).re

/-- One column in each real window is simultaneously safe for all selected labels.
Source: `03-separation.tex:149–172`; `08-mixed.tex:615–644`. -/
def RawSafeWindowsOn {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (T.test i))
    (P : Bool → (j : Fin m) → Space j.val → Prop) (K : ℝ) (H : RateThreshold m) : Prop :=
  ∀ i a, (T.test i).geometry.commonStart < a →
    (∀ u ∈ Set.Icc a (a + R.safeIntervalLength), H.Ready (T.test i).path u) →
    ∃ u ∈ Set.Icc a (a + R.safeIntervalLength), RawSafeColumnOn (E i) H K P u

/-- The three raw estimates needed by a meromorphic chart on selected labels.
Source: `08-mixed.tex:607–644`. -/
structure RawWindowBoundsOn {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (T.test i))
    (P : Bool → (j : Fin m) → Space j.val → Prop) (K : ℝ) (H : RateThreshold m) : Prop where
  growth : RawBandBoundOn T E P K H
  fringe : RawFringeBoundOn T E P K H
  windows : RawSafeWindowsOn T E P K H

/-- A common constant and comparison threshold give meromorphic raw bounds and
safe columns in every requested window. Source: `08-mixed.tex:607–644`. -/
def RawWindowGrowthOn {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (T.test i))
    (P : Bool → (j : Fin m) → Space j.val → Prop) : Prop :=
  EventuallyInThreshold T (fun K H => 0 ≤ K ∧ RawWindowBoundsOn T E P K H)

/-- Full raw growth, fringe growth and window safety after the common start of the rooms, at a fixed
constant and threshold. Source: `03-separation.tex:149–172`; `08-mixed.tex:607–644`; `02-flags.tex:852–858`. -/
def RawGrowthAt {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (T.test i)) (K : ℝ) (H : RateThreshold m) : Prop :=
  (∀ i sign (j : Fin m) (α : Space j.val), R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
    ∀ word ∈ R.derivatives, ∀ z, z ∈ ((T.test i).geometry.room sign j).belowSide →
        z ∈ (E i).domain sign ⟨j.castSucc, α⟩ →
      H.Ready (T.test i).path z.re →
      logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * (((T.test i).geometry.determination sign j).scale j z).re +
          K * (T.test i).path.enteringExceptional j) ∧
  (∀ i sign (j : Fin m) (α : Space j.val), R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
    ∀ word ∈ R.derivatives, ∀ z, z ∈ ((T.test i).geometry.room sign j).fringe →
        z ∈ (E i).domain sign ⟨j.castSucc, α⟩ →
      H.Ready (T.test i).path z.re →
      logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * (((T.test i).geometry.determination sign j).scale j z).re) ∧
  ∀ i a, (T.test i).geometry.commonStart < a →
    (∀ u ∈ Set.Icc a (a + R.safeIntervalLength), H.Ready (T.test i).path u) →
    ∃ u ∈ Set.Icc a (a + R.safeIntervalLength), RawSafeColumn (E i) H K u

end Hilbert16.OneRateLayers
