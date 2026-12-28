import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexRootFieldBounds
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketRealControls.PacketSourceAdmission
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagCalculus.TrialReference
import Hilbert16.Blueprint.FlagCalculus.TrialResiduals
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.GraphForwardCoverage
import Hilbert16.CleanRoom.Calculus.GraphJets
import Hilbert16.CleanRoom.Calculus.HistoryComparison
import Hilbert16.CleanRoom.Calculus.HistoryResidual
import Hilbert16.CleanRoom.Calculus.OldBandRead
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RequestRooms.AngularRooms
/-! # The inverse graph of a regular square on the original tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag₀ : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {origin : RootCertificate P A}
  {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : StageHistory origin Y B}
  {indices : Fin q → Fin (d + 1)} {reg : Stage.Regular Y indices}
  {room : PacketRealImplicitRoom (Stage.system Y indices H.ready reg)}
  {branch : RealOrdinaryBranch room.problem}

/-- The selected graph representative is the germ of the root of the
actual old comparison equation. The old residual trace, bounded
independent derivatives and common inverse all use that same equation.
Source: `04-calculus.tex:825–939,943–969,998–1004`. -/
structure RetainedComparisonRoot {Lift : Type}
    (levels : Bool → Fin (m + 1) → LiftedVectorFunction Lift (n + k) q) (erase : Lift → Tag)
    (problem : RealRegularImplicitProblem (n + k) q) (branch : RealOrdinaryBranch problem)
    {R : PacketRequest m n k b} (test : PacketTest F n b R)
    (oldDemand : Fin q → PacketRequest m (n + q) k (Fin.append b u))
    (previousOrder broadOrder N derivatives : ℕ) (broadRadius M L : ℝ)
    (sign : Bool) (band : Fin m) (z : ℂ) (lift : Lift)
    (raw : Fin q → LiftedFunction Tag ((n + q) + k)) where
  comparison : HistoryComparison problem branch test oldDemand
    previousOrder broadOrder N broadRadius sign band z raw
  residual : HistoryResidual comparison
  root : ComplexTubeRoot comparison.trial
  field : ComplexRootFieldBounds comparison.equation (derivatives + 1) M L
  fixed_graph : ∃ rep : VectorRepresentativeAt (levels sign band.castSucc) lift (test.input z),
    erase lift = comparison.chart.lift ∧
      (levels sign band.castSucc).value rep.representative =ᶠ[𝓝 (test.input z)] root.value

/-- The actual old reference at a forward real argument of this
member. The branch and all old data come from the stage square.
Source: `04-calculus.tex:795–819,839–855`. -/
def OriginalComparisonReferenceAt
    (graph : LiftedImplicitGraph (Stage.system Y indices H.ready reg) room branch)
    {R : PacketRequest m n k b} {ι : Type} (tests : ControlledPacketTests F b R ι)
    {oldRequest : PacketRequest m (n + q) k (Fin.append b u)}
    {oldTests : ι → PacketTest F (n + q) (Fin.append b u) oldRequest}
    (flags : ∀ i, PacketFlagEvaluation (Y 0).core (oldTests i)) (i : ι) (t : ℝ) : Prop :=
  let real := packetRealSourcePath (tests.test i) t
  let old := realOrdinaryGraphInput real (branch.value real)
  real ∈ graph.realDomain ∧ old ∈ (Y 0).core.realDomain ∧
    (tests.test i).path.referenceBackground t = (Y 0).core.realBackgroundFunction old ∧
    ∀ sign, (flags i).lift sign (Y 0).core.firstBand = (Y 0).core.realLift old

/-- The supplied seed reads the composite ordinary real jets at the
actual moving anchors as well as the original flag paths and marks.
Source: `04-calculus.tex:795–819,831–855`. -/
def OriginalComparisonSeed
    (graph : LiftedImplicitGraph (Stage.system Y indices H.ready reg) room branch)
    {R : PacketRequest m n k b} {ι : Type} (tests : ControlledPacketTests F b R ι)
    (order : ℕ)
    (reference : RealImplicitReferenceFamily (Stage.system Y indices H.ready reg) room.problem branch tests)
    {oldRequest : PacketRequest m (n + q) k (Fin.append b u)}
    (oldTests : ι → PacketTest F (n + q) (Fin.append b u) oldRequest)
    (flags : ∀ i, PacketFlagEvaluation (Y 0).core (oldTests i)) : Prop :=
  OldComparisonFlagSeed tests reference oldTests flags ∧
    ∀ i a, a ≤ order → ∀ j : Fin (n + q),
      let t := (tests.test i).workingAnchor
      realJet a (fun v => (((oldTests i).ordinary.real_reference v j : ℝ) : ℂ)) t =
      realJet a (fun v => ((Fin.append ((tests.test i).ordinary.real_reference v)
        (branch.value (packetRealSourcePath (tests.test i) v))) j : ℂ)) t

/-- The prescribed backstep and numerical comparisons fix the forward
target set for a single prepared family. Source: `04-calculus.tex:46–77,839–855`. -/
structure OriginalComparisonTarget {R : PacketRequest m n k b} {ι : Type}
    (tests : ControlledPacketTests F b R ι) (far : RateThreshold m) where
  index : ι
  sign : Bool
  band : Fin m
  point : ℂ
  in_band : point ∈ usablePacketBand (tests.test index) sign band
  positive_height : 0 < signedHeight sign point
  after_backstep : (tests.test index).workingAnchor - R.backstep ≤ point.re
  ready : tests.threshold.Ready (tests.test index).path point.re
  farther : far.Ready (tests.test index).path point.re

/-- Comparison takes place at each marked target after the original
anchor and common numerical thresholds, in the actual branch room.
Source: `04-calculus.tex:46–77,795–855,889–939`. -/
abbrev ReadyComparisonSample
    (graph : LiftedImplicitGraph (Stage.system Y indices H.ready reg) room branch)
    {R : PacketRequest m n k b} {ι : Type} (tests : ControlledPacketTests F b R ι)
    {oldRequest : PacketRequest m (n + q) k (Fin.append b u)}
    {oldTests : ι → PacketTest F (n + q) (Fin.append b u) oldRequest}
    (flags : ∀ i, PacketFlagEvaluation (Y 0).core (oldTests i))
    (far : RateThreshold m) :=
  {a : OriginalComparisonTarget tests far //
    OriginalComparisonReferenceAt (H := H) graph tests flags a.index a.point.re}

/-- Old interpolation covers the whole broad unknown fiber of every
ready original target. The returned old evaluations produce exactly
the comparison and residual germs that identify the selected graph.
Source: `04-calculus.tex:34–77,795–855,943–969`. -/
def ComparisonFamilyResult
    (graph : LiftedImplicitGraph (Stage.system Y indices H.ready reg) room branch)
    {R : PacketRequest m n k b} {ι : Type} (tests : ControlledPacketTests F b R ι)
    {oldRequest : PacketRequest m (n + q) k (Fin.append b u)}
    {oldTests : ι → PacketTest F (n + q) (Fin.append b u) oldRequest}
    (flags : ∀ i, PacketFlagEvaluation (Y 0).core (oldTests i))
    (oldDemand : Fin q → PacketRequest m (n + q) k (Fin.append b u))
    (previousOrder broadOrder N derivatives : ℕ) : Prop :=
  ∃ (far : RateThreshold m) (broadRadius M L C : ℝ),
    0 < broadRadius ∧ 1 ≤ M ∧ 1 ≤ L ∧ 0 < C ∧
    (∀ e ∈ far.comparisons, ∃ d ∈ tests.threshold.comparisons, e.1 = d.1) ∧
    ∃ marks : ι → Bool → Fin m → graph.Lift,
      (∀ i sign band, graph.erase (marks i sign band) = (flags i).lift sign band) ∧
      (∀ i sign t, OriginalComparisonReferenceAt (H := H) graph tests flags i t →
        marks i sign (Y 0).core.firstBand = graph.realLift (packetRealSourcePath (tests.test i) t)) ∧
      ∃ roots : ∀ a : ReadyComparisonSample (H := H) graph tests flags far,
        RetainedComparisonRoot graph.atDepth graph.erase room.problem branch
          (tests.test a.val.index) oldDemand previousOrder broadOrder N derivatives broadRadius M L
          a.val.sign a.val.band a.val.point (marks a.val.index a.val.sign a.val.band)
          (fun i => (Y (indices i)).core.raw a.val.sign ⟨a.val.band.castSucc, 0⟩),
        ∃ (oldReads : ∀ a, (roots a).comparison.OldReads H indices)
          (traceReads : ∀ a, (roots a).residual.OldReads H indices),
        (∀ a, (roots a).comparison.KeepsReadings (oldReads a) ∧
          (roots a).residual.KeepsReadings ((flags a.val.index).lift a.val.sign) (traceReads a)) ∧
        (∃ precision : ℝ, 0 < precision ∧
          ∀ a, (roots a).residual.ExponentiallySmallSeams C precision) ∧
        (∀ a, (roots a).comparison.trial.constant ≤ C ∧
          (roots a).residual.piecewise.derivativeConstant ≤ C ∧
          (roots a).residual.piecewise.seamConstant ≤ C) ∧
        let targets := Σ a : ReadyComparisonSample (H := H) graph tests flags far, {x : ComplexSpace q //
          ‖x - branchTaylor branch.value (tests.test a.val.index) (broadOrder - 1) a.val.point‖ ≤
            broadRadius * |a.val.point.im| ^ broadOrder}
        ∀ i : Fin q, ∃ (working : PacketRequest m (n + q) k (Fin.append b u))
          (trials : ControlledPacketTests F (Fin.append b u) working targets)
          (evaluation : ∀ a, PacketEvaluation (Y (indices i)).core (trials.test a)),
          (oldDemand i).Refines working ∧
          Nonempty (DifferentiatedPacketBounds trials evaluation) ∧
          ∀ a : targets,
            let s := a.1.val
            let V := (roots a.1).comparison
            let read : OldBandRead (H.laws (indices i)) (oldDemand i)
                s.sign s.band 0 s.point (ordinaryGraphInput ((tests.test s.index).input s.point) a.2.val) :=
              oldReads a.1 a.2.val (V.broad_room a.2.val a.2.property) i
            read.state.request = working ∧ HEq ((read.state.family.test) ()) (trials.test a) ∧
              read.mark = (evaluation a).lift s.sign s.band ∧
              ∀ word, read.jet word =
                ((evaluation a).raw s.sign ⟨s.band.castSucc, 0⟩).jet word s.point

/-- The actually anchored old seed is served by the same comparison
construction as every other original admitted family.
Source: `04-calculus.tex:34–77,795–855,943–969`. -/
def CoversComparisonRequest
    (graph : LiftedImplicitGraph (Stage.system Y indices H.ready reg) room branch)
    (previousOrder broadOrder identify N : ℕ) (request : PacketRequest m n k b) : Prop :=
  ∃ (plan : QuantitativePacketPlan request)
    (oldDemand : Fin q → PacketRequest m (n + q) k (Fin.append b u)),
    identify ≤ plan.working.jetOrder ∧ N + request.jetOrder + 2 ≤ plan.working.jetOrder ∧
    (∃ (tests : ControlledPacketTests F b plan.working ℕ) (sub : ℕ → ℕ),
      tests.Covers plan.comparisons ∧ tests.InAngularRooms ∧
      Nonempty (OrdinaryTaylorControl tests plan.working.taylorOrder) ∧
      PacketSourceAdmission graph.realDomain tests ∧ StrictMono sub ∧
      (∀ a, packetRealSourcePath (tests.test a) (tests.test a).workingAnchor =
        eraseGraphState (B.point (sub a))) ∧
      ∃ (reference : RealImplicitReferenceFamily (Stage.system Y indices H.ready reg) room.problem branch tests)
        (oldRequest : PacketRequest m (n + q) k (Fin.append b u))
        (oldTests : ℕ → PacketTest F (n + q) (Fin.append b u) oldRequest)
        (flags : ∀ i, PacketFlagEvaluation (Y 0).core (oldTests i)),
        OriginalComparisonSeed (H := H) graph tests previousOrder reference oldTests flags ∧
          ComparisonFamilyResult (H := H) graph tests flags oldDemand previousOrder broadOrder N request.jetOrder) ∧
    ∀ (ι : Type) (tests : ControlledPacketTests F b plan.working ι),
      tests.Covers plan.comparisons → tests.InAngularRooms →
      OrdinaryTaylorControl tests plan.working.taylorOrder →
      PacketSourceAdmission graph.realDomain tests →
      ∀ (reference : RealImplicitReferenceFamily (Stage.system Y indices H.ready reg) room.problem branch tests)
        (oldRequest : PacketRequest m (n + q) k (Fin.append b u))
        (oldTests : ι → PacketTest F (n + q) (Fin.append b u) oldRequest)
        (flags : ∀ i, PacketFlagEvaluation (Y 0).core (oldTests i)),
        OldComparisonFlagSeed tests reference oldTests flags →
        ComparisonFamilyResult (H := H) graph tests flags oldDemand previousOrder broadOrder N request.jetOrder

/-- The identifying orders of this graph are fixed before any
subsequent finite request on it. Source: `04-calculus.tex:825–855,927–939`. -/
def FixedComparisonGraph
    (graph : LiftedImplicitGraph (Stage.system Y indices H.ready reg) room branch) : Prop :=
  ∃ (previousOrder broadOrder identify : ℕ),
    (∀ i : Fin q, (H.laws (indices i)).choose.coherenceOrder ≤ previousOrder) ∧
    previousOrder + 2 < broadOrder ∧ broadOrder ≤ identify ∧
    ∀ (request : PacketRequest m n k b) (N : ℕ), identify < N →
      CoversComparisonRequest (H := H) graph previousOrder broadOrder identify N request

/-- The eventual reference data are available at all sufficiently late
real arguments. This also applies to the cofinal constructed family.
Source: `04-calculus.tex:795–819,839–855`. -/
theorem OriginalComparisonReferenceAt.eventually
    {graph : LiftedImplicitGraph (Stage.system Y indices H.ready reg) room branch}
    {R : PacketRequest m n k b} {ι : Type} {tests : ControlledPacketTests F b R ι}
    {oldRequest : PacketRequest m (n + q) k (Fin.append b u)}
    {oldTests : ι → PacketTest F (n + q) (Fin.append b u) oldRequest}
    {flags : ∀ i, PacketFlagEvaluation (Y 0).core (oldTests i)}
    {reference : RealImplicitReferenceFamily (Stage.system Y indices H.ready reg) room.problem branch tests}
    (admission : PacketSourceAdmission graph.realDomain tests)
    (seed : OldComparisonFlagSeed tests reference oldTests flags) (i : ι) :
    ∃ start, (tests.test i).workingAnchor ≤ start ∧
      max (reference.start i) (oldTests i).workingAnchor ≤ start ∧
      ∀ t, start < t → OriginalComparisonReferenceAt (H := H) graph tests flags i t := by
  obtain ⟨a, forward⟩ := admission i
  let start := max (max ((tests.test i).workingAnchor) a)
    (max (reference.start i) (oldTests i).workingAnchor)
  have old : max (reference.start i) (oldTests i).workingAnchor ≤ start := le_max_right _ _
  refine ⟨start, (le_max_left _ _).trans (le_max_left _ _), old, ?_⟩
  intro t late
  have real := forward t ((le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt late))
  have fromReference := (le_max_left _ _).trans_lt (old.trans_lt late)
  exact ⟨real, reference.context_room i t fromReference, reference.background i t fromReference,
    fun sign => seed.2 i sign t (old.trans_lt late)⟩

/-- The eventual forward reader is a projection of comparison on the
original rate-ready targets, with the old reference and fixed marks.
Source: `04-calculus.tex:839–855,905–939,998–1004`. -/
theorem FixedComparisonGraph.forwardCoverage
    {graph : LiftedImplicitGraph (Stage.system Y indices H.ready reg) room branch}
    (fixed : FixedComparisonGraph (H := H) graph) : GraphForwardCoverage graph := by
  obtain ⟨_, _, identify, _, _, _, requests⟩ := fixed
  refine ⟨identify, ?_⟩
  intro request N larger
  obtain ⟨plan, _, identifying, working, _, trials⟩ := requests request N larger
  refine ⟨plan, identifying, working, ?_⟩
  intro ι tests cover rooms taylor admission reference seedRequest oldTests flags seed
  obtain ⟨far, _, _, _, _, _, _, _, _, comparisons, marks, oldMark, first, roots, _⟩ :=
    trials ι tests cover rooms taylor admission reference seedRequest oldTests flags seed
  have eventual (i : ι) := OriginalComparisonReferenceAt.eventually (H := H) admission seed i
  let start := fun i => (eventual i).choose
  have hstart i : max ((tests.test i).workingAnchor) (max (reference.start i)
      (oldTests i).workingAnchor) ≤ start i :=
    max_le ((eventual i).choose_spec.1) ((eventual i).choose_spec.2.1)
  have localRef i t (late : start i < t) :=
    (eventual i).choose_spec.2.2 t late
  refine ⟨far, start, hstart, ?_, comparisons, marks, oldMark, ?_, ?_⟩
  · intro i t late
    exact (localRef i t late).1
  · intro i sign t late
    exact first i sign t (localRef i t late)
  · intro a
    let sample : ReadyComparisonSample (H := H) graph tests flags far :=
      ⟨⟨a.index, a.sign, a.band, a.point, a.in_band, a.positive_height,
        ((sub_le_self _ plan.working.backstep_nonnegative).trans
          (((eventual a.index).choose_spec.1).trans a.after_start.le)), a.ready, a.farther⟩,
        localRef a.index a.point.re a.after_start⟩
    obtain ⟨rep, _⟩ := (roots sample).fixed_graph
    exact ⟨rep⟩

/-- Every later request is served on the selected lifted inverse graph
with its original real branch, even when the working order increases.
Source: `04-calculus.tex:210–241,675–687,825–1004`. -/
def InverseGraphOnComparisonTubesRound3 (H : StageHistory origin Y B)
    (indices : Fin q → Fin (d + 1)) (reg : Stage.Regular Y indices) : Prop :=
  ∃ (room : PacketRealImplicitRoom (Stage.system Y indices H.ready reg))
    (branch : RealOrdinaryBranch room.problem)
    (graph : LiftedImplicitGraph (Stage.system Y indices H.ready reg) room branch),
    FixedComparisonGraph (H := H) graph

#print axioms OriginalComparisonReferenceAt.eventually
#print axioms FixedComparisonGraph.forwardCoverage
#print axioms InverseGraphOnComparisonTubesRound3

end Hilbert16.CleanRoom
