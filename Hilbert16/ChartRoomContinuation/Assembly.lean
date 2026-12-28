import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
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
import Hilbert16.ChartRoomContinuation.InterpolantContext
import Hilbert16.ChartRoomContinuation.MatchingCoveredGrowth
import Hilbert16.EliminationCenterPackages.Pending.PlannedStartRestrictionInstallation
import Hilbert16.FramePolynomial.AtomicPayloadContext
import Hilbert16.FramePolynomial.ChartRoomContinuationStatement
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadReady
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.PreparedCohortRecipes
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.NestedChartContinuation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.Histories
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputReady
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputRooms
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.Availability
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CanonicalEvaluation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.DifferentiatedBounds
/-! # Assembly of chart-room continuation from its remaining constructions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.RawPackets Hilbert16.RawPacketCovers
  Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Hilbert16.LocalElimination
  Hilbert16.InversePackets.DatumEstimates Hilbert16.TerminalAtlas.InitialChartData
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
  {Core : PacketCore Tag F n b} {D : PacketData Core} {ι : Type}

/-- The selected ordinary formula and the canonical determination of its retained
free path. The unit strip comes from the interpolation request.
Source: `04-calculus.tex:695–786,795–812`. -/
structure InterpolatedMember {R : PacketRequest m n k b} (E : FlagChartExtension C)
    (t : PacketTest F n b R) where
  request : OrdinaryInterpolationRequest n b
  scheme : OrdinaryInterpolationScheme request
  sample : OrdinaryInterpolationDatum request
  bump : ℝ
  bump_positive : 0 < bump
  bump_le : bump ≤ scheme.scale
  formula : LowerJetInterpolant request sample scheme.scale bump scheme.constant
  strip_width : request.width = 1
  entire : t.path.domain = Set.univ
  value : t.ordinary.value = formula.test.value
  reference : ∀ u, t.path.start < u → ∀ l,
    (t.path.referenceBackground u l : ℂ) = E.background (formula.test.value u) l
  range : Set (ComplexSpace n)
  compact : IsCompact range
  chart : range ⊆ E.domain
  maps : Set.MapsTo formula.test.value (interpolationStrip 1) range
  determination : ∀ sign j, t.geometry.determination sign j =
    chartDetermination E t.path formula.test.value formula.test.domain
      formula.test.domain_open formula.test.holomorphic

/-- At every later order the actual interpolated path of a saturated flag
has the canonical real and angular estimates. The test family supplies its
common cap controls. Source: `02-flags.tex:264–288,338–503`,
`04-calculus.tex:46–77,795–812`. -/
def InterpolatedPathEstimates : Prop :=
  ∀ {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {ι : Type} (B : ControlledPacketTests F b R ι)
    (i : ι) (I : InterpolatedMember E (B.test i)), (∃ A : FlagSequence F, Saturated A) →
    ∀ (N : ℕ) (S₀ : ℝ), ∃ T, S₀ ≤ T ∧
      Nonempty (PathEstimates (B.test i).path
        (fun _ _ => chartDetermination E (B.test i).path I.formula.test.value
          I.formula.test.domain I.formula.test.domain_open I.formula.test.holomorphic) N 4 T)

/-- One threshold and one group of controls govern the family before its
nonreal samples are prescribed. Source: `04-calculus.tex:46–57,695–786`. -/
def SampleSelection {Q R : PacketRequest m n k b}
    (A : ControlledPacketTests F b (D.plan Q).working ι)
    (Ev : ∀ i, PacketEvaluation Core (A.test i)) (atoms : List (PacketAtom Core))
    (μ : VanishingModulus) (select : ComplexPathLiftControl → (ι → ℂ) → Prop) : Prop :=
  ∃ K : ComplexPathLiftControl, ∃ H : RateThreshold m,
    (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
    ∀ points : ι → ℂ,
      (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
      (∀ i j a, 0 < a → a ≤ (D.plan Q).working.taylorOrder →
        ‖realJet a (fun u => ((A.test i).ordinary.real_reference u j : ℂ))
          (points i).re‖ ≤ μ.value (points i).re) →
      (∀ i, H.Ready (A.test i).path (points i).re) →
      (∀ i, points i ∈ (A.test i).ordinary.domain ∧ points i ∈ (A.test i).path.domain) →
      (∀ i a, a ∈ atoms → points i ∈ a.domain (Ev i)) →
      (∀ i, (points i).im ≠ 0) →
      (∀ i, ∃ sign band, points i ∈ ((A.test i).geometry.room sign band).domain) →
      (∀ i, (fun j => ((A.test i).ordinary.real_reference (points i).re j : ℂ)) ∈
        (D.plan R).working.ordinary.smaller) → select K points

/-- The common selected chart family at the output working request and its
actual sample and contour data. Source: `03-separation.tex:39–43,91–112,141–147`,
`04-calculus.tex:223–241,695–786,795–817`. -/
structure SelectedRooms {Q R : PacketRequest m n k b} (E : FlagChartExtension C)
    (A : ControlledPacketTests F b (D.plan Q).working ι)
    (B : ControlledPacketTests F b (D.plan R).working ι)
    (points : ι → ℂ) (K : ComplexPathLiftControl) : Prop where
  covers : B.Covers (D.plan R).comparisons
  rooms : FixedChartRooms E B.test
  angles : ChartJoinAngles A.test B.test
  half : ∀ i j, (B.test i).geometry.epsilon j ≤ 1 / 2
  bands : ∀ i sign j, points i ∈ ((A.test i).geometry.room sign j).domain →
    points i ∈ ((B.test i).geometry.room sign j).domain
  interpolated : ∀ i, Nonempty (InterpolatedMember E (B.test i))
  freeLog : ∀ i, (B.test i).path.freeLog = (A.test i).path.freeLog
  jets : ∀ i, TestsJetEquivalent D.coherenceOrder (A.test i) (B.test i) (points i)
  input : ∀ i, (B.test i).input (points i) = (A.test i).input (points i)
  anchor : ∀ i, (B.test i).workingAnchor ≤ (points i).re
  ready : ∀ i, B.threshold.Ready (B.test i).path (points i).re
  common_bound : B.commonBound ≤ K.constant
  small_jets : ∀ L u, (B.smallJets L).value u ≤ (K.smallJets L).value u
  geometry_error : ∀ u, B.geometry_error.value u ≤ K.geometryError.value u
  polylog_bound : ∀ i, (B.test i).geometry.polylogPower ≤ K.polylogPower
  buffer_bound : ∀ i, (B.test i).geometry.bufferPower ≤ K.bufferPower
  zero : ∀ i (j : Fin n), (∀ z, (A.test i).ordinary.value z j = 0) →
    (∀ z, (B.test i).ordinary.value z j = 0) ∧ (∀ u, (B.test i).ordinary.real_reference u j = 0)
  affine : ∀ i (p : ℕ) (M : Fin p → Fin n → ℝ),
    (∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) →
      (∀ z, OrdinaryConstraint b M ((B.test i).ordinary.value z)) ∧
      (∀ u, OrdinaryConstraint b M (fun j => ((B.test i).ordinary.real_reference u j : ℂ)))

/-- The finite sample atoms are evaluated with the prescribed local germs in
the actual new chart tests. Source: `04-calculus.tex:223–241,663–694,839–846`. -/
structure SampleAtoms {Q R : PacketRequest m n k b}
    {A : ControlledPacketTests F b (D.plan Q).working ι}
    {B : ControlledPacketTests F b (D.plan R).working ι}
    (old : ∀ i, PacketEvaluation Core (A.test i))
    (next : ∀ i, PacketEvaluation Core (B.test i)) (atoms : List (PacketAtom Core))
    (points : ι → ℂ) : Prop where
  domains : ∀ i a, a ∈ atoms → points i ∈ a.domain (next i)
  germs : ∀ i a, a ∈ atoms →
    ∀ (r : RepresentativeAt a.function ((a.evaluation (old i)).lift) ((A.test i).input (points i)))
      (r' : RepresentativeAt a.function ((a.evaluation (next i)).lift) ((B.test i).input (points i))),
      a.function.value r.representative =ᶠ[𝓝 ((A.test i).input (points i))]
        a.function.value r'.representative

/-- The bare chart selects one controlled family of interpolants and exposes
the actual band seed that preserves its requested atoms.
Source: `04-calculus.tex:93–122,223–241,663–694,695–817`. -/
def InitialSamples : Prop :=
  ∀ {m n k : ℕ} {F : FlagSignature m k} {b : Space n} (C : RealFlagCoordinates F n b)
    (hm : 0 < m) (E : FlagChartExtension C),
  let D := initialChartRetainedData C hm E
  let P := Hilbert16.TerminalAtlas.initialChartCore C hm E C.freeDomain C.free_open Set.Subset.rfl
  ∀ (R Q : PacketRequest m n k b), initialChartRetainedInputReady D R Q → ∀ (ι : Type)
    (A : ControlledPacketTests F b (D.plan Q).working ι) (Ev : ∀ i, PacketEvaluation P (A.test i)),
    FixedChartRooms E A.test → OrdinaryTaylorControl A (D.plan Q).working.taylorOrder →
    ∀ atoms : List (PacketAtom P), D.coherenceOrder ≤ (D.plan R).working.jetOrder →
    ∀ μ : VanishingModulus, SampleSelection (R := R) A Ev atoms μ fun K points =>
      ∃ (B : ControlledPacketTests F b (D.plan R).working ι)
        (Fv : ∀ i, PacketEvaluation P (B.test i)),
          SelectedRooms E A B points K ∧ SampleAtoms Ev Fv atoms points ∧
          ∀ i, (Fv i).lift = fun _ j => flagBandLift (B.test i).path j

/-- One selected frame family carries the original local atoms and the exact
smaller-demand growth on each member that will be installed as a state.
Source: `03-separation.tex:91–112,141–147`, `04-calculus.tex:46–77,223–241,288–310,695–817`. -/
def FrameSamples : Prop :=
  ∀ {a m n k : ℕ} {Kr : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
    {model : PrimitiveCertificate Kr} {C : RealFlagCoordinates F n b}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
    {V : Set (Space k)} (P : ChartFramePacket A word E V),
  (∀ (R : PacketRequest m n k b) (ι : Type)
    (T : ControlledPacketTests F b (P.data.plan R).working ι),
    P.data.familyRooms R ι T ↔ ∀ i, ChartTestRooms E (T.test i)) →
  (∀ sign α, let g := P.core.raw sign α
    ∀ (tag : FlagLift F) (r : g.Representative), ∃ rep : g.Representative,
      g.tag rep = tag ∧ g.domain rep = g.domain r ∧ g.value rep = g.value r) →
  ∀ (R Q : PacketRequest m n k b), initialChartRetainedInputReady P.data R Q → ∀ (ι : Type)
    (T : ControlledPacketTests F b (P.data.plan Q).working ι)
    (Ev : ∀ i, PacketEvaluation P.core (T.test i)),
    (∀ i, ChartFrameBackgroundEvaluation E P.regular (Ev i)) →
    T.Covers (P.data.plan Q).comparisons → FixedChartRooms E T.test →
    OrdinaryTaylorControl T (P.data.plan Q).working.taylorOrder →
    ∀ atoms : List (PacketAtom P.core), P.data.coherenceOrder ≤ (P.data.plan R).working.jetOrder →
    ∀ μ : VanishingModulus, SampleSelection (R := R) T Ev atoms μ fun K points =>
      ∃ (B : ControlledPacketTests F b (P.data.plan R).working ι)
        (Fv : ∀ i, PacketEvaluation P.core (B.test i)),
          SelectedRooms E T B points K ∧ SampleAtoms Ev Fv atoms points ∧
          (∀ i, ChartFrameBackgroundEvaluation E P.regular (Fv i)) ∧
          ∀ i L, L.Refines (P.data.plan R).working →
            PacketLabelGrowth (B.reindex (fun _ : Unit => i)) (fun _ => Fv i) L
              (P.data.uniform_forward_anchors.growthBound L)

/-- Frame samples whose evaluations also cover the requested labels and background
uses past one threshold for each member.
Source: `03-separation.tex:91–112,132–147`, `04-calculus.tex:46–77,95–109`. -/
def FrameSamplesWithCoverageAt
    {a m n k : ℕ} {Kr : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
    {model : PrimitiveCertificate Kr} {C : RealFlagCoordinates F n b}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
    {V : Set (Space k)} (P : ChartFramePacket A word E V) : Prop :=
  (∀ (R : PacketRequest m n k b) (ι : Type)
    (T : ControlledPacketTests F b (P.data.plan R).working ι),
    P.data.familyRooms R ι T ↔ ∀ i, ChartTestRooms E (T.test i)) →
  (∀ sign α, let g := P.core.raw sign α
    ∀ (tag : FlagLift F) (r : g.Representative), ∃ rep : g.Representative,
      g.tag rep = tag ∧ g.domain rep = g.domain r ∧ g.value rep = g.value r) →
  ∀ (R Q : PacketRequest m n k b), initialChartRetainedInputReady P.data R Q → ∀ (ι : Type)
    (T : ControlledPacketTests F b (P.data.plan Q).working ι)
    (Ev : ∀ i, PacketEvaluation P.core (T.test i)),
    (∀ i, ChartFrameBackgroundEvaluation E P.regular (Ev i)) →
    T.Covers (P.data.plan Q).comparisons → FixedChartRooms E T.test →
    OrdinaryTaylorControl T (P.data.plan Q).working.taylorOrder →
    ∀ atoms : List (PacketAtom P.core), P.data.coherenceOrder ≤ (P.data.plan R).working.jetOrder →
    ∀ μ : VanishingModulus, SampleSelection (R := R) T Ev atoms μ fun K points =>
      ∃ (B : ControlledPacketTests F b (P.data.plan R).working ι)
        (Fv : ∀ i, PacketEvaluation P.core (B.test i)),
          SelectedRooms E T B points K ∧ SampleAtoms Ev Fv atoms points ∧
          (∀ i, ChartFrameBackgroundEvaluation E P.regular (Fv i)) ∧
          (∀ i, PacketFamilyCoverage (B.reindex (fun _ : Unit => i)) (fun _ => Fv i)) ∧
          ∀ i L, L.Refines (P.data.plan R).working →
            PacketLabelGrowth (B.reindex (fun _ : Unit => i)) (fun _ => Fv i) L
              (P.data.uniform_forward_anchors.growthBound L)

-- The same sample property on each concrete frame.
def FrameSamplesWithCoverage : Prop :=
  ∀ {a m n k : ℕ} {Kr : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
    {model : PrimitiveCertificate Kr} {C : RealFlagCoordinates F n b}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
    {V : Set (Space k)} (P : ChartFramePacket A word E V),
    FrameSamplesWithCoverageAt P

/-- The payload and its context use the same selected ordinary interpolants
and the same retained bands and lifts. The payload calculation supplies the
requested local atoms and differentiated bounds on the selected tests.
Source: `03-separation.tex:91–112,141–147`, `04-calculus.tex:223–241,245–313,695–817`. -/
def PayloadSamples : Prop :=
  ∀ {a n m extra s : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {presentation : TerminalAtomicPresentation T}
    {H : AtomicFrameChart presentation} {X : AtomicFrameContext H}
    (P : AtomicFrameCohort X)
    (hstates : ∀ h, ∃ Q : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
      (X.packet.data.availability.state h).request = (X.packet.data.plan Q).working)
    (prepare : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point →
      PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
    (refines : ∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
      R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom X.packet.core)
    (L : FrameLibraryData X.packet.data (atomicFramePayloadSource P) prepare refines W)
    (prepareWords : PreparationReadsWords prepare)
    (A : PacketTuple X.packet.core s) (index : Fin s → ι)
    (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (Z : ItemDomainLists H.scaleCount H.ordinaryCount H.point)
    (fit : FramePolyPayloadLaterFit prepare A p Z
      (fun e => L.growthBound (index e)) L.contextGrowthBound),
  AtomicFrameCohortConcretePlanSources P →
  PlannedResponseStartRestrictions X.packet.data →
  let D := atomicFramePolyPayload_contextualData P hstates prepare refines W L prepareWords A index hindex p Z fit
  let valid := atomicFramePolyPayload_evaluations P hstates prepare refines W L prepareWords A index hindex p Z fit
  ∀ (R Q : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point),
    FramePolyPayloadReady X.packet.data hstates (atomicFramePayloadSource P) prepare refines
      W L prepareWords A index hindex p Z fit R Q → ∀ (κ : Type)
    (B : ControlledPacketTests _ H.point (D.plan Q).working κ)
    (Ev : ∀ i, PacketEvaluation _ (B.test i)),
    valid.accepts Q κ B Ev → B.Covers (D.plan Q).comparisons → FixedChartRooms X.extension B.test →
    OrdinaryTaylorControl B (D.plan Q).working.taylorOrder →
    ∀ atoms, D.coherenceOrder ≤ (D.plan R).working.jetOrder →
    ∀ μ : VanishingModulus, SampleSelection (R := R) B Ev atoms μ fun K points =>
      ∃ (B' : ControlledPacketTests _ H.point (D.plan R).working κ)
        (Fv : ∀ i, PacketEvaluation _ (B'.test i)),
          SelectedRooms X.extension B B' points K ∧ SampleAtoms Ev Fv atoms points ∧
          valid.accepts R κ B' Fv ∧ Nonempty (DifferentiatedPacketBounds B' Fv) ∧
          ∀ i L', L'.Refines (D.plan R).working →
            PacketLabelGrowth (B'.reindex (fun _ : Unit => i)) (fun _ => Fv i) L'
              (D.uniform_forward_anchors.growthBound L')

/-- The selected payload test and evaluation retain the original local
atoms and the cohort's admission. The history is registered from those
seeds at the selected request.
Source: `03-separation.tex:91–112,142–147,1211–1218`,
`04-calculus.tex:46–77,223–241,245–313,695–817`. -/
def CohortSampleAdmissions : Prop :=
  ∀ {a n m extra s : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {presentation : TerminalAtomicPresentation T}
    {H : AtomicFrameChart presentation} {X : AtomicFrameContext H}
    (P : AtomicFrameCohort X)
    (hstates : ∀ h, ∃ Q : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
      (X.packet.data.availability.state h).request = (X.packet.data.plan Q).working)
    (prepare : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point →
      PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
    (refines : ∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
      R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom X.packet.core)
    (L : FrameLibraryData X.packet.data (atomicFramePayloadSource P) prepare refines W)
    (prepareWords : PreparationReadsWords prepare)
    (A : PacketTuple X.packet.core s) (index : Fin s → ι)
    (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (Z : ItemDomainLists H.scaleCount H.ordinaryCount H.point)
    (fit : FramePolyPayloadLaterFit prepare A p Z
      (fun e => L.growthBound (index e)) L.contextGrowthBound),
  AtomicFrameCohortConcretePlanSources P →
  PlannedResponseStartRestrictions X.packet.data →
  let D := atomicFramePolyPayload_contextualData P hstates prepare refines W L prepareWords A index hindex p Z fit
  let valid := atomicFramePolyPayload_evaluations P hstates prepare refines W L prepareWords A index hindex p Z fit
  ∀ (R Q : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point),
    FramePolyPayloadReady X.packet.data hstates (atomicFramePayloadSource P) prepare refines
      W L prepareWords A index hindex p Z fit R Q → ∀ (κ : Type)
    (B : ControlledPacketTests _ H.point (D.plan Q).working κ)
    (Ev : ∀ i, PacketEvaluation _ (B.test i)),
    valid.accepts Q κ B Ev → B.Covers (D.plan Q).comparisons → FixedChartRooms X.extension B.test →
    OrdinaryTaylorControl B (D.plan Q).working.taylorOrder →
    ∀ atoms, D.coherenceOrder ≤ (D.plan R).working.jetOrder →
    ∀ μ : VanishingModulus, SampleSelection (R := R) B Ev atoms μ fun K points =>
      ∃ (B' : ControlledPacketTests _ H.point (D.plan R).working κ)
        (Fv : ∀ i, PacketEvaluation _ (B'.test i)),
          SelectedRooms X.extension B B' points K ∧ SampleAtoms Ev Fv atoms points ∧
          valid.accepts R κ B' Fv

/-- The exact tests and lifts of a chosen payload family are represented in
one supply with the payload's label growth. Source: `03-separation.tex:91–112,1211–1218`,
`04-calculus.tex:34–77,288–313`. -/
def SelectedPayloadHistory (D : PacketData Core) {R : PacketRequest m n k b}
    {κ : Type} (B : ControlledPacketTests F b (D.plan R).working κ)
    (Ev : ∀ i, PacketEvaluation Core (B.test i)) : Prop :=
  ∃ (supply : PacketPathSupply Core D) (history : κ → supply.History),
    AvailabilityLabelGrowth supply D.uniform_forward_anchors.growthBound ∧
    ∀ i, (supply.state (history i)).request = (D.plan R).working ∧
      HEq ((supply.state (history i)).family.test ()) (B.test i) ∧
      ((supply.state (history i)).evaluation ()).lift = (Ev i).lift

/-- Select the payload interpolation and its history together after the
sample points have been given. Source: `03-separation.tex:91–112,1211–1218`,
`04-calculus.tex:46–77,223–241,291–313,695–817`. -/
def PayloadSamplesWithHistories : Prop :=
  ∀ {a n m extra s : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {presentation : TerminalAtomicPresentation T}
    {H : AtomicFrameChart presentation} {X : AtomicFrameContext H}
    (P : AtomicFrameCohort X)
    (hstates : ∀ h, ∃ Q : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
      (X.packet.data.availability.state h).request = (X.packet.data.plan Q).working)
    (prepare : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point →
      PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
    (refines : ∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
      R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom X.packet.core)
    (L : FrameLibraryData X.packet.data (atomicFramePayloadSource P) prepare refines W)
    (prepareWords : PreparationReadsWords prepare)
    (A : PacketTuple X.packet.core s) (index : Fin s → ι)
    (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (Z : ItemDomainLists H.scaleCount H.ordinaryCount H.point)
    (fit : FramePolyPayloadLaterFit prepare A p Z
      (fun e => L.growthBound (index e)) L.contextGrowthBound),
  AtomicFrameCohortConcretePlanSources P →
  PlannedResponseStartRestrictions X.packet.data →
  let D := atomicFramePolyPayload_contextualData P hstates prepare refines W L prepareWords A index hindex p Z fit
  let valid := atomicFramePolyPayload_evaluations P hstates prepare refines W L prepareWords A index hindex p Z fit
  ∀ (R Q : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point),
    FramePolyPayloadReady X.packet.data hstates (atomicFramePayloadSource P) prepare refines
      W L prepareWords A index hindex p Z fit R Q → ∀ (κ : Type)
    (B : ControlledPacketTests _ H.point (D.plan Q).working κ)
    (Ev : ∀ i, PacketEvaluation _ (B.test i)),
    valid.accepts Q κ B Ev → B.Covers (D.plan Q).comparisons → FixedChartRooms X.extension B.test →
    OrdinaryTaylorControl B (D.plan Q).working.taylorOrder →
    ∀ atoms, D.coherenceOrder ≤ (D.plan R).working.jetOrder →
    ∀ μ : VanishingModulus, SampleSelection (R := R) B Ev atoms μ fun K points =>
      ∃ (B' : ControlledPacketTests _ H.point (D.plan R).working κ)
        (Fv : ∀ i, PacketEvaluation _ (B'.test i)),
          SelectedRooms X.extension B B' points K ∧ SampleAtoms Ev Fv atoms points ∧
          valid.accepts R κ B' Fv ∧ SelectedPayloadHistory D B' Fv

/-- The estimates for a selected interpolant give its fitted retained chart room.
Source: `04-calculus.tex:695–786,795–812`. -/
theorem chartRetainedTestRoom_of_estimates
    {R : PacketRequest m n k b} (B : ControlledPacketTests F b R ι) (i : ι)
    (rooms : ChartTestRooms E (B.test i)) (I : InterpolatedMember E (B.test i))
    (estimates : ∀ (N : ℕ) (S₀ : ℝ), ∃ T, S₀ ≤ T ∧ Nonempty (PathEstimates (B.test i).path
      (fun _ _ => chartDetermination E (B.test i).path I.formula.test.value
        I.formula.test.domain I.formula.test.domain_open I.formula.test.holomorphic) N 4 T)) :
    initialChartRetainedTestRoom E (B.test i) := by
  obtain ⟨X, region, _⟩ := chartInterpolant_context_of_estimates E I.formula
    I.bump_positive I.bump_le I.strip_width (B.test i).path (B.free_rules i)
    I.reference I.compact I.chart I.maps 4 le_rfl estimates
  obtain ⟨Y, region'⟩ := X.congr I.value.symm
  refine ⟨rooms, Y, fun sign j => (I.determination sign j).trans ?_⟩
  exact chartDetermination_congr E (B.test i).path I.value.symm (region'.trans region).symm
    _ _ _ _

private theorem retainedRoom (estimates : InterpolatedPathEstimates)
    (saturation : ∃ A : FlagSequence F, Saturated A)
    {R : PacketRequest m n k b} (B : ControlledPacketTests F b R ι) (i : ι)
    (rooms : ChartTestRooms E (B.test i)) (I : InterpolatedMember E (B.test i)) :
    initialChartRetainedTestRoom E (B.test i) :=
  chartRetainedTestRoom_of_estimates B i rooms I
    (estimates E B i I saturation)

private def memberState {R : PacketRequest m n k b} (B : ControlledPacketTests F b R ι)
    (Ev : ∀ i, PacketEvaluation Core (B.test i))
    (bounds : DifferentiatedPacketBounds B Ev) (i : ι) : PacketPathState Core :=
  ⟨R, B.reindex (fun _ : Unit => i), fun _ => Ev i, bounds.onSubfamily (fun _ : Unit => i)⟩

private def assembleLift {Q R : PacketRequest m n k b}
    {A : ControlledPacketTests F b (D.plan Q).working ι}
    {B : ControlledPacketTests F b (D.plan R).working ι}
    {old : ∀ i, PacketEvaluation Core (A.test i)} {next : ∀ i, PacketEvaluation Core (B.test i)}
    {atoms : List (PacketAtom Core)} {points : ι → ℂ} {K : ComplexPathLiftControl}
    (room : SelectedRooms E A B points K) (sample : SampleAtoms old next atoms points)
    (order : D.coherenceOrder ≤ (D.plan R).working.jetOrder)
    (supply : PacketPathSupply Core D) (history : ι → supply.History)
    (agrees : ∀ i, (supply.state (history i)).request = (D.plan R).working ∧
      HEq ((supply.state (history i)).family.test ()) (B.test i) ∧
      ((supply.state (history i)).evaluation ()).lift = (next i).lift) :
    ComplexPacketLiftFamily A old atoms points K where
  request := R
  family := B
  evaluation := next
  covers := room.covers
  order := order
  supply := supply
  history := history
  history_request := fun i => (agrees i).1
  history_test := fun i => (agrees i).2.1
  history_lifts := fun i => (agrees i).2.2
  freeLog := room.freeLog
  jets := room.jets
  input := room.input
  anchor := room.anchor
  ready := room.ready
  common_bound := room.common_bound
  small_jets := room.small_jets
  geometry_error := room.geometry_error
  polylog_bound := room.polylog_bound
  buffer_bound := room.buffer_bound
  domains := sample.domains
  germs := sample.germs

/-- Sample selection and retained rooms for one initial chart suffice to
register its histories and lift the family.
Source: `03-separation.tex:91–112,142–147,1211–1287` and `04-calculus.tex:663–817`. -/
theorem initialChartRoomLifts_of_selection
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
    (retain : ∀ {R : PacketRequest m n k b} {ι : Type}
      (B : ControlledPacketTests F b R ι) (i : ι), ChartTestRooms E (B.test i) →
      InterpolatedMember E (B.test i) → initialChartRetainedTestRoom E (B.test i))
    (select :
      let D := initialChartRetainedData C hm E
      let P := Hilbert16.TerminalAtlas.initialChartCore C hm E C.freeDomain C.free_open Set.Subset.rfl
      ∀ (R Q : PacketRequest m n k b), initialChartRetainedInputReady D R Q → ∀ (ι : Type)
        (A : ControlledPacketTests F b (D.plan Q).working ι) (Ev : ∀ i, PacketEvaluation P (A.test i)),
        FixedChartRooms E A.test → OrdinaryTaylorControl A (D.plan Q).working.taylorOrder →
        ∀ atoms : List (PacketAtom P), D.coherenceOrder ≤ (D.plan R).working.jetOrder →
        ∀ μ : VanishingModulus, SampleSelection (R := R) A Ev atoms μ fun K points =>
          ∃ (B : ControlledPacketTests F b (D.plan R).working ι)
            (Fv : ∀ i, PacketEvaluation P (B.test i)),
              SelectedRooms E A B points K ∧ SampleAtoms Ev Fv atoms points ∧
              ∀ i, (Fv i).lift = fun _ j => flagBandLift (B.test i).path j) :
    InitialChartRoomLifts C hm E := by
  classical
  intro R Q ready ι A Ev rooms taylor atoms order μ
  obtain ⟨K, H, supported, selectFamily⟩ := select R Q ready ι A Ev rooms taylor atoms order μ
  refine ⟨K, H, supported, ?_⟩
  intro points past small late domains atomsOld nonreal angular inside
  obtain ⟨B, Fv, out, sample, lifts⟩ :=
    selectFamily points past small late domains atomsOld nonreal angular inside
  let D := initialChartRetainedData C hm E
  let fitted := FittedSelectedState C hm E C.free_open Set.Subset.rfl
  have closed : ContinuationClosedAtJoins fitted := by
    intro state hs R later _
    obtain ⟨next, selected, ⟨step, collars, window⟩, _⟩ :=
      fittedSelectedState_continue C hm E C.free_open Set.Subset.rfl state hs R later
    exact ⟨next, selected, step, fun sign j hj _ => collars sign j hj, window⟩
  obtain ⟨supply, add, state, provenance⟩ := initialChart_addClosedStatesAtJoins D fitted closed
  let seed := fun i => (Fv i).flag
  let chart := Hilbert16.TerminalAtlas.initialChartFittedPlan_chart C E hm C.free_open Set.Subset.rfl R
  let base := fun i => canonicalEvaluation (B.test i) chart (seed i)
  let bounds := fittedDifferentiatedBounds C hm E C.free_open Set.Subset.rfl R B seed
  let s := fun i => memberState B base bounds i
  have selected (i : ι) : fitted (s i) := by
    obtain ⟨I⟩ := out.interpolated i
    have room := retain B i (out.rooms.1 i) I
    exact ⟨⟨lifts i, out.half i, room.2⟩, room.1, ⟨R, rfl⟩⟩
  have allFit (h : supply.History) : ∃ U, (supply.state h).request = (D.plan U).working := by
    rcases provenance h with ⟨old, same⟩ | fresh
    · rw [same]
      exact (fittedAvailability_selected C hm E C.free_open Set.Subset.rfl old).2.2
    · exact fresh.2.2
  have agrees (i : ι) : (supply.state (add (s i) (selected i))).request = (D.plan R).working ∧
      HEq ((supply.state (add (s i) (selected i))).family.test ()) (B.test i) ∧
      ((supply.state (add (s i) (selected i))).evaluation ()).lift = (Fv i).lift := by
    rw [state (s i) (selected i)]
    exact ⟨rfl, HEq.rfl, rfl⟩
  exact ⟨assembleLift out sample order supply (fun i => add (s i) (selected i)) agrees,
    rfl, out.rooms, out.angles, out.bands, allFit, out.zero, out.affine⟩

#print axioms initialChartRoomLifts_of_selection

private theorem initialAssembly (estimates : InterpolatedPathEstimates) (select : InitialSamples)
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C) :
    InitialChartRoomLifts C hm E :=
  initialChartRoomLifts_of_selection C hm E
    (fun B i rooms I => retainedRoom estimates ⟨C.flag, C.flag_saturated⟩ B i rooms I)
    (select C hm E)

/-- The selected frame can register each tested state with its exact
request-level growth on the same datum.
Source: `03-separation.tex:91–112,1211–1287`, `04-calculus.tex:34–77,288–310`. -/
def ChartFrameGrowthSupply
    {a : ℕ} {Kr : ScalarKernel a} {model : PrimitiveCertificate Kr}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)} {V : Set (Space k)}
    (P : ChartFramePacket A word E V) : Prop :=
    ∃ (supply : PacketPathSupply P.core P.data)
      (add : ∀ s : PacketPathState P.core, ChartFrameRetainedState (P := P) s →
        (∀ L, L.Refines s.request →
          PacketLabelGrowth s.family s.evaluation L (P.data.uniform_forward_anchors.growthBound L)) →
        supply.History),
      AvailabilityLabelGrowth supply P.data.uniform_forward_anchors.growthBound ∧
      ∀ s selected growth, supply.state (add s selected growth) = s

/-- The frame arm of chart-room continuation. -/
def FrameChartRoomContinuation : Prop :=
  ∀ {a m n k : ℕ} {Kr : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
        {model : PrimitiveCertificate Kr} {C : RealFlagCoordinates F n b}
        {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
        {V : Set (Space k)} (P : ChartFramePacket A word E V),
      (∀ (R : PacketRequest m n k b) (ι : Type)
        (T : ControlledPacketTests F b (P.data.plan R).working ι),
        P.data.familyRooms R ι T ↔ ∀ i, ChartTestRooms E (T.test i)) →
      (∀ sign α,
        let g := P.core.raw sign α
        ∀ (tag : FlagLift F) (r : g.Representative), ∃ rep : g.Representative,
          g.tag rep = tag ∧ g.domain rep = g.domain r ∧ g.value rep = g.value r) →
      ChartRoomLifts P.data E
        ⟨fun _ _ _ eval => ∀ i, ChartFrameBackgroundEvaluation E P.regular (eval i)⟩
        (initialChartRetainedInputReady P.data)

/-- The cohort arm of chart-room continuation. -/
def CohortChartRoomContinuation : Prop :=
  ∀ {a n m extra s : ℕ} {S : OpenSystem a n m}
        {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
        {T : DivergentTerminalGraph G sequence} {presentation : TerminalAtomicPresentation T}
        {H : AtomicFrameChart presentation} {X : AtomicFrameContext H}
        (P : AtomicFrameCohort X)
        (hstates : ∀ h, ∃ Q : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
          (X.packet.data.availability.state h).request = (X.packet.data.plan Q).working)
        (prepare : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point →
          PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
        (refines : ∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
          R.Refines (prepare R))
        {ι : Type} (W : ι → FrameAtom X.packet.core)
        (L : FrameLibraryData X.packet.data (atomicFramePayloadSource P) prepare refines W)
        (prepareWords : PreparationReadsWords prepare)
        (A : PacketTuple X.packet.core s) (index : Fin s → ι)
        (hindex : ∀ e, (W (index e)).core = A.core e)
        (p : PacketPolynomial s) (Z : ItemDomainLists H.scaleCount H.ordinaryCount H.point)
        (fit : FramePolyPayloadLaterFit prepare A p Z
          (fun e => L.growthBound (index e)) L.contextGrowthBound),
      AtomicFrameCohortConcretePlanSources P →
      PlannedResponseStartRestrictions X.packet.data →
      ChartRoomLifts
        (atomicFramePolyPayload_contextualData P hstates prepare refines W L prepareWords A index hindex p Z fit)
        X.extension
        (atomicFramePolyPayload_evaluations P hstates prepare refines W L prepareWords A index hindex p Z fit)
        (FramePolyPayloadReady X.packet.data hstates (atomicFramePayloadSource P) prepare refines
          W L prepareWords A index hindex p Z fit)

/-- Register the selected frame samples on their original datum. -/
theorem frameChartRoomLifts_of_covered_samples (estimates : InterpolatedPathEstimates)
    {a : ℕ} {Kr : ScalarKernel a} {model : PrimitiveCertificate Kr}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)} {V : Set (Space k)}
    (P : ChartFramePacket A word E V) (select : FrameSamplesWithCoverageAt P)
    (admission : ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (P.data.plan R).working ι),
      P.data.familyRooms R ι T ↔ ∀ i, ChartTestRooms E (T.test i))
    (copies : ∀ sign α, let g := P.core.raw sign α
      ∀ (tag : FlagLift F) (r : g.Representative), ∃ rep : g.Representative,
        g.tag rep = tag ∧ g.domain rep = g.domain r ∧ g.value rep = g.value r)
    (registered : ChartFrameGrowthSupply P) :
    ChartRoomLifts P.data E ⟨fun _ _ _ eval => ∀ i, ChartFrameBackgroundEvaluation E P.regular (eval i)⟩
      (initialChartRetainedInputReady P.data) := by
  classical
  obtain ⟨supply, add, growth, state⟩ := registered
  intro R Q ready ι T Ev frame cover rooms taylor atoms order μ
  obtain ⟨K, H, supported, selectFamily⟩ :=
    select admission copies R Q ready ι T Ev frame cover rooms taylor atoms order μ
  refine ⟨K, H, supported, ?_⟩
  intro points past small late domains atomsOld _occurrences nonreal angular inside
  obtain ⟨B, Fv, out, sample, frame', coverage, bound⟩ :=
    selectFamily points past small late domains atomsOld nonreal angular inside
  obtain ⟨E', ⟨bounds⟩, lifts, _⟩ := P.chart_bounds R ι B out.covers out.rooms.1 Fv frame'
  let s := fun i => memberState B E' bounds i
  have selected (i : ι) : ChartFrameRetainedState (P := P) (s i) := by
    obtain ⟨I⟩ := out.interpolated i
    have room := retainedRoom estimates ⟨P.data.regime.flag, P.data.regime.flag_saturated⟩
      B i (out.rooms.1 i) I
    exact ⟨room.1, out.half i, room.2⟩
  have exactGrowth (i : ι) (L : PacketRequest m n k b) (refines : L.Refines (s i).request) :
      PacketLabelGrowth (s i).family (s i).evaluation L (P.data.uniform_forward_anchors.growthBound L) :=
    labelGrowth_of_matching_covered_lifts (P.data.plan R) (B.reindex (fun _ : Unit => i))
      (fun _ => E' i) (fun _ => Fv i) (fun _ => lifts i) L refines.growthDemand
      (PacketFamilyCoverage.of_bounds (s i).bounds.toUniformPacketBounds)
      (coverage i) (bound i L refines)
  let history := fun i => add (s i) (selected i) (exactGrowth i)
  have agrees (i : ι) : (supply.state (history i)).request = (P.data.plan R).working ∧
      HEq ((supply.state (history i)).family.test ()) (B.test i) ∧
      ((supply.state (history i)).evaluation ()).lift = (Fv i).lift := by
    dsimp only [history]
    rw [state (s i) (selected i) (exactGrowth i)]
    exact ⟨rfl, HEq.rfl, lifts i⟩
  exact ⟨assembleLift out sample order supply history agrees, rfl, out.rooms, out.angles,
    frame', ⟨growth, out.bands⟩, out.zero, out.affine⟩

/-- Assemble a single frame using the uniformly available sample construction. -/
theorem frameChartRoomLifts_of_samples (estimates : InterpolatedPathEstimates) (select : FrameSamplesWithCoverage)
    {a : ℕ} {Kr : ScalarKernel a} {model : PrimitiveCertificate Kr}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)} {V : Set (Space k)}
    (P : ChartFramePacket A word E V)
    (admission : ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (P.data.plan R).working ι),
      P.data.familyRooms R ι T ↔ ∀ i, ChartTestRooms E (T.test i))
    (copies : ∀ sign α, let g := P.core.raw sign α
      ∀ (tag : FlagLift F) (r : g.Representative), ∃ rep : g.Representative,
        g.tag rep = tag ∧ g.domain rep = g.domain r ∧ g.value rep = g.value r)
    (registered : ChartFrameGrowthSupply P) :
    ChartRoomLifts P.data E ⟨fun _ _ _ eval => ∀ i, ChartFrameBackgroundEvaluation E P.regular (eval i)⟩
      (initialChartRetainedInputReady P.data) :=
  frameChartRoomLifts_of_covered_samples estimates P (select P) admission copies registered

/-- The selected payload samples with their histories give the cohort arm. -/
theorem cohortChartRoomContinuation_of_samplesWithHistories
    (payload : PayloadSamplesWithHistories) : CohortChartRoomContinuation := by
  intro a n m extra s S G sequence T presentation H X P hstates prepare refines ι W L prepareWords A index
    hindex p Z fit sources restrictions R Q ready κ B Ev accepts cover rooms taylor atoms order μ
  obtain ⟨K, threshold, supported, selectFamily⟩ :=
    payload P hstates prepare refines W L prepareWords A index hindex p Z fit sources restrictions
      R Q ready κ B Ev accepts cover rooms taylor atoms order μ
  refine ⟨K, threshold, supported, ?_⟩
  intro points past small late domains atomsOld _occurrences nonreal angular inside
  obtain ⟨B', Fv, out, sample, valid, supply, history, growth, agrees⟩ :=
    selectFamily points past small late domains atomsOld nonreal angular inside
  exact ⟨assembleLift out sample order supply history agrees, rfl, out.rooms, out.angles,
    valid, ⟨growth, out.bands⟩, out.zero, out.affine⟩

/-- Assemble the three chart continuations on their corresponding cores. -/
theorem chartRoom_continuation_of_arms (estimates : InterpolatedPathEstimates)
    (initial : InitialSamples) (frame : FrameChartRoomContinuation)
    (cohort : CohortChartRoomContinuation) : ChartRoomContinuation := by
  refine ⟨initialAssembly estimates initial, frame, ?_⟩
  intro a n m extra s S G sequence T presentation H X P hstates prepare refines ι W L prepareWords A index
    hindex p Z fit sources restrictions _
  exact cohort P hstates prepare refines W L prepareWords A index hindex p Z fit sources restrictions

#print axioms frameChartRoomLifts_of_samples
#print axioms cohortChartRoomContinuation_of_samplesWithHistories
#print axioms chartRoom_continuation_of_arms

end Hilbert16.FramePolynomial.ChartRoomAssembly
