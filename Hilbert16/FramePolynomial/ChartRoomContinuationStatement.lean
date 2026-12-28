import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCenterPackages.Pending.PlannedStartRestrictionInstallation
import Hilbert16.FramePolynomial.AtomicPayloadContext
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadReady
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.PreparedCohortRecipes
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputReady
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputRooms
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.TerminalAtlas.InitialChartCore
/-! # Complex continuation of chart tests on the three chart cores

The interpolation of the complex points is made for every controlled family satisfying the common
flag controls, in the fixed angular rooms of one finite request, and returns the interpolation
families with their full-domain bounds in the planned rooms of the output request. On the chart
cores below the families are those whose tests are in the chart rooms; no path context of the input
tests is asked.
Source: 03-separation.tex:78–112; 04-calculus.tex:46–52,663–668,695–794.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.RawPackets Hilbert16.RawPacketCovers
  Hilbert16.OneRateLayers Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates

/-- The selected initial chart interpolates the lower jets at the given
nonreal points. Both families have fixed angular parameters. Each retained
join of the input keeps its chosen angle in the lifted family.
The input family has a common Taylor bound. Its positive jets at the
samples obey the chosen modulus and its real references lie in the smaller box. The prescribed band contains its
sample after interpolation, hence the sample is also in the ordinary
domain. The continuing histories use the fitted requests of the chart.
The representative agreement is the local germ in `ComplexPacketLiftFamily`.
Source: `03-separation.tex:91–112,142–147,1211–1287`,
`04-calculus.tex:46–77,223–241,695–713,745–786,795–812`. -/
def InitialChartRoomLifts {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C) : Prop :=
  let D := initialChartRetainedData C hm E
  let P := Hilbert16.TerminalAtlas.initialChartCore C hm E C.freeDomain C.free_open Set.Subset.rfl
  ∀ (R Q : PacketRequest m n k b), initialChartRetainedInputReady D R Q → ∀ (ι : Type)
    (A : ControlledPacketTests F b (D.plan Q).working ι)
    (Ev : ∀ i, PacketEvaluation P (A.test i)),
    FixedChartRooms E A.test →
    OrdinaryTaylorControl A (D.plan Q).working.taylorOrder →
    ∀ atoms : List (PacketAtom P), D.coherenceOrder ≤ (D.plan R).working.jetOrder →
      ∀ μ : VanishingModulus, ∃ K : ComplexPathLiftControl, ∃ H : RateThreshold m,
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
            (D.plan R).working.ordinary.smaller) →
            ∃ L : ComplexPacketLiftFamily A Ev atoms points K,
              L.request = R ∧
              FixedChartRooms E L.family.test ∧
              ChartJoinAngles A.test L.family.test ∧
              (∀ i sign j, points i ∈ ((A.test i).geometry.room sign j).domain →
                points i ∈ ((L.family.test i).geometry.room sign j).domain) ∧
              (∀ h, ∃ U, (L.supply.state h).request = (D.plan U).working) ∧
              (∀ i (j : Fin n), (∀ z, (A.test i).ordinary.value z j = 0) →
                (∀ z, (L.family.test i).ordinary.value z j = 0) ∧
                (∀ u, (L.family.test i).ordinary.real_reference u j = 0)) ∧
              ∀ i (p : ℕ) (M : Fin p → Fin n → ℝ),
                (∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) →
                  (∀ z, OrdinaryConstraint b M ((L.family.test i).ordinary.value z)) ∧
                  (∀ u, OrdinaryConstraint b M
                    (fun j => ((L.family.test i).ordinary.real_reference u j : ℂ)))

/-- The chart continuation for the chart rooms on the three chart cores: the initial chart datum
at its retained readiness; the datum of a chart frame packet whose rooms are the chart rooms, on
evaluations with the chart backgrounds, at the same readiness; and the payload datum of an atomic
framed polynomial on its admitted evaluations, at its payload readiness. At a ready input, every
family of tests in the chart rooms at common angular parameters with admitted evaluations
and common Taylor control has the local germ agreement and the lifts of `ChartRoomLifts`
at samples whose positive jets obey the prescribed modulus.
The same lift preserves the angles at retained joins. The complex-point interpolation builds
the continuation with the full-domain bounds for each such family (interpolation family estimate,
04-calculus.tex:745–787), and the returned families are in the rooms of the output request
(04-calculus.tex:791–794).
Source: `03-separation.tex:78–112,142–147`, `04-calculus.tex:46–52,223–241,663–668,695–794`. -/
def ChartRoomContinuation : Prop :=
    (∀ {m n k : ℕ} {F : FlagSignature m k} {b : Space n} (C : RealFlagCoordinates F n b)
        (hm : 0 < m) (E : FlagChartExtension C),
      InitialChartRoomLifts C hm E) ∧
    (∀ {a m n k : ℕ} {Kr : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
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
        (initialChartRetainedInputReady P.data)) ∧
    (∀ {a n m extra s : ℕ} {S : OpenSystem a n m}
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
      ChartRoomAssembly.PreparedCohortRecipes P L index →
      ChartRoomLifts
        (atomicFramePolyPayload_contextualData P hstates prepare refines W L prepareWords A index hindex p Z fit)
        X.extension
        (atomicFramePolyPayload_evaluations P hstates prepare refines W L prepareWords A index hindex p Z fit)
        (FramePolyPayloadReady X.packet.data hstates (atomicFramePayloadSource P) prepare refines
          W L prepareWords A index hindex p Z fit))

end Hilbert16.FramePolynomial
