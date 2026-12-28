import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameSource
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.PacketEvaluationStartRestriction
import Hilbert16.Blueprint.Pending.PacketStartRestriction
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCenterPackages.Pending.PlannedStartRestrictionInstallation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.AtomicCohortRooms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ConcreteRawRetagging
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.FamilyCertificate
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.FrameEvaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.NestedChartContinuation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputRooms
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.OneRateLayers.PathSupply.Pending.ContinuableClosed
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.JointChartFramePacket.ChartStartRestrictionGeometry
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedStateContinueRetained
/-! # Complete paths with the original atomic frame seeds -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.InversePackets.DatumEstimates Hilbert16.RawPacketCovers Hilbert16.LocalElimination

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
  {H : AtomicFrameChart A} {X : AtomicFrameContext H}

private theorem context_after_restriction
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
    {P Q : FreePath F} {f g : ℂ → ComplexSpace n}
    {D : Bool → Fin m → BandDetermination P} {D' : Bool → Fin m → BandDetermination Q}
    (path : P = Q) (value : f = g) (determination : HEq D D')
    (context : ∃ C : ChartPathContext E P f,
      ∀ sign j, D sign j = chartDetermination E P f C.region C.region_open C.analytic) :
    ∃ C : ChartPathContext E Q g,
      ∀ sign j, D' sign j = chartDetermination E Q g C.region C.region_open C.analytic := by
  subst Q
  subst g
  cases eq_of_heq determination
  exact context

private theorem background_of_restriction
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr} {hE : FlagChartRegular E}
    {core : PacketCore (FlagLift F) F n b}
    {R : PacketRequest m n k b} {u v : PacketTest F n b R} {s a : ℝ}
    (cut : PacketTestStartRestriction u v s a)
    {old : PacketEvaluation core u} {new : PacketEvaluation core v}
    (data : PacketStartEvaluationAgreement old new)
    (background : ChartFrameBackgroundEvaluation E hE old) :
    ChartFrameBackgroundEvaluation E hE new := by
  constructor
  · intro sign j z hz
    rw [cut.domains sign j] at hz
    simpa only [chartFramePreimage, cut.ordinary] using background.1 sign j hz.1
  · intro l sign label word z hz
    have member : z ∈ chartFramePreimage u E.domain := by
      simpa only [chartFramePreimage, cut.ordinary] using hz
    rw [show (new.backgroundRaw l sign label).jet word z = (old.backgroundRaw l sign label).jet word z
      from congrFun (congrFun (data.atom_jets (.backgroundRaw l sign label)) word) z, cut.input]
    exact background.2 l sign label word z member

/-- A finite state on the context's chart whose exact test supports
every original frame seed at the state's band lifts.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77,95–122. -/
def AtomicFrameCohortSeedState (P : AtomicFrameCohort X)
    (s : PacketPathState X.packet.core) : Prop :=
  ChartFrameRetainedState (P := X.packet) s ∧
  (∃ R, s.request = (X.packet.data.plan R).working) ∧
  ChartFrameBackgroundEvaluation X.extension X.packet.regular (s.evaluation ()) ∧
  ∀ i : P.Index, ∃ Eᵢ : PacketEvaluation (P.member i).core (s.family.test ()),
    ChartFrameBackgroundEvaluation X.extension X.packet.regular Eᵢ ∧
    Eᵢ.lift = (s.evaluation ()).lift

/-- At every later request, continue on the same chart path and use the
installed common response to evaluate all frame members on one smaller
test. The later start and working anchor can be raised together while
retaining the actual joins and all member tags.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77,95–122. -/
theorem AtomicFrameCohort.seedState_continue (P : AtomicFrameCohort X)
    (sources : AtomicFrameCohortConcretePlanSources P)
    (restrictions : PlannedResponseStartRestrictions X.packet.data)
    (old : PacketPathState X.packet.core)
    (selected : ChartFrameRetainedState (P := X.packet) old)
    (R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
    (later : LaterRequestExtension old.request R) :
    ∃ new : PacketPathState X.packet.core,
      AtomicFrameCohortSeedState P new ∧ PathContinuation old R new := by
  obtain ⟨mid, midSelected, step, working⟩ :=
    chartFramePacket_retainedState_continue_nested X.packet sources.raw_representative_copies
      old selected R later
  rcases mid with ⟨W, family, ev, bounds⟩
  dsimp only at working
  subst W
  obtain ⟨chart, half, context⟩ := midSelected
  have covers : family.Covers (X.packet.data.plan R).comparisons := by
    simp [ControlledPacketTests.Covers, X.comparisons]
  have rooms := ((atomicFrameCohort_testwiseRooms P).family_iff R Unit family).2
    (fun i => by cases i; exact chart)
  let seed (i : Unit) := (ev i).flag
  let N := X.packet.data.planned_response R Unit family covers rooms seed
  obtain ⟨start, anchor, restriction⟩ := restrictions R Unit family covers rooms seed
  obtain ⟨_, Nrooms, Nbackground, members⟩ := P.response R Unit family covers rooms seed
  let s (i : Unit) := max (N.family.test i).geometry.commonStart (family.test i).geometry.commonStart
  let a (i : Unit) := max (N.family.test i).workingAnchor (family.test i).workingAnchor
  have backstep (i : Unit) : s i = a i - (X.packet.data.plan R).working.backstep := by
    unfold s a
    rw [(N.family.test i).geometry_backstep, (family.test i).geometry_backstep]
    exact max_sub_sub_right _ _ _
  obtain ⟨cut⟩ := packet_start_restriction_proof X.packet.core _ Unit
    N.family N.evaluation N.bounds s a (fun _ => le_max_left _ _)
    (fun _ => le_max_left _ _) backstep
  let new : PacketPathState X.packet.core :=
    ⟨(X.packet.data.plan R).working, cut.controlled.family, cut.evaluation, cut.differentiated.bounds⟩
  have second := cut.controlled.tests ()
  have first := restriction ()
  obtain ⟨newRooms, newContext⟩ := chartRooms_context_of_startRestriction _ _ _ _ second
    (le_max_left _ _) (Nrooms ())
    (context_after_restriction first.path.symm (congrArg OrdinaryTest.value first.ordinary).symm
      first.determination.symm context)
  have newEpsilon : (new.family.test ()).geometry.epsilon = (family.test ()).geometry.epsilon :=
    second.epsilon.trans first.epsilon
  have newLifts : (new.evaluation ()).lift = (ev ()).lift :=
    (cut.agreement ()).lifts.trans (funext fun sign => funext fun j => N.lifts () sign j)
  have newBackground : ChartFrameBackgroundEvaluation X.extension X.packet.regular (new.evaluation ()) :=
    background_of_restriction second (cut.agreement ()) (Nbackground ())
  refine ⟨new, ⟨⟨newRooms, fun j => ?_, newContext⟩, ⟨R, rfl⟩, newBackground, ?_⟩, ?_⟩
  · change (new.family.test ()).geometry.epsilon j ≤ 1 / 2
    rw [newEpsilon]
    exact half j
  · intro i
    obtain ⟨E', background, lifts⟩ := members i
    obtain ⟨E'', agreement⟩ := packetEvaluation_startRestriction_exists second (E' ())
    exact ⟨E'', background_of_restriction second agreement (background ()),
      agreement.lifts.trans ((funext fun sign => funext fun j => lifts () sign j).trans
        (cut.agreement ()).lifts.symm)⟩
  · obtain ⟨⟨hr, compatible, joins, samePath, earlier, lifts, contours⟩, collars, window⟩ := step
    refine ⟨⟨hr, compatible, joins, ?_, ?_, newLifts.trans lifts, ?_⟩, ?_, window⟩
    · have path : (new.family.test ()).path = (family.test ()).path := second.path.trans first.path
      have ordinary : (new.family.test ()).ordinary = (family.test ()).ordinary :=
        second.ordinary.trans first.ordinary
      unfold SamePacketPath
      rw [path, ordinary]
      exact samePath
    · rw [second.anchor]
      exact earlier.trans (le_max_right _ _)
    · intro sign j hj
      refine ⟨(congrFun newEpsilon j).trans (contours sign j hj).1, fun u hu hold => ?_⟩
      have hstart : (family.test ()).geometry.commonStart < u := by
        rw [(new.family.test ()).geometry.common_start sign j, second.start] at hu
        exact (le_max_right _ _).trans_lt hu
      rw [(second.rooms sign j).2.1, (first.rooms sign j).2.1]
      exact (contours sign j hj).2 u (by
        rwa [(family.test ()).geometry.common_start sign j]) hold
    · intro sign j hj z hz after
      change z ∈ ((new.family.test ()).geometry.room sign j).collar at hz
      rw [second.collars sign j, first.collars sign j] at hz
      exact collars sign j hj z hz.1.1 after

/-- The continued state supplies the seed condition for the original
chart-frame library. The context is the member indexed by `none`.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–122. -/
theorem AtomicFrameCohortSeedState.seeds {P : AtomicFrameCohort X}
    {s : PacketPathState X.packet.core} (state : AtomicFrameCohortSeedState P s) :
    let source (o : Option P.Index) :=
      chartFrameSource X.extension X.packet.regular (Option.elim o (FrameAtom.context X.packet.core) P.member)
    ∀ x : Option P.Index, ∃ ev : ∀ i, PacketEvaluation (source x).core (s.family.test i),
      (∀ i, (source x).Good s.request (s.family.test i) (ev i)) ∧
      ∀ i, (ev i).lift = (s.evaluation i).lift := by
  intro source x
  obtain ⟨chart, _, background, members⟩ := state
  cases x with
  | none =>
    exact ⟨s.evaluation, fun i => by cases i; exact ⟨background, chart.1⟩, fun _ => rfl⟩
  | some j =>
    obtain ⟨E, hE, lift⟩ := members j
    exact ⟨fun i => match i with | () => E, fun i => by cases i; exact ⟨hE, chart.1⟩,
      fun i => by cases i; exact lift⟩

/-- Register each test of one supplied family with its common bounds and
all the exact cohort seeds. The first state of each continuation has the
family's original test and band lifts.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77,95–122. -/
theorem AtomicFrameCohort.seedStates_of_family (P : AtomicFrameCohort X)
    {R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point} {ι : Type}
    (family : ControlledPacketTests H.signature H.point (X.packet.data.plan R).working ι)
    (evaluation : ∀ i, PacketEvaluation X.packet.core (family.test i))
    (covers : family.Covers (X.packet.data.plan R).comparisons)
    (rooms : ∀ i, ChartTestRooms X.extension (family.test i))
    (backgrounds : ∀ i, ChartFrameBackgroundEvaluation X.extension X.packet.regular (evaluation i))
    (half : ∀ i j, (family.test i).geometry.epsilon j ≤ 1 / 2)
    (context : ∀ i, ∃ C : ChartPathContext X.extension
      (family.test i).path (family.test i).ordinary.value,
      ∀ sign j, (family.test i).geometry.determination sign j =
        chartDetermination X.extension (family.test i).path (family.test i).ordinary.value
          C.region C.region_open C.analytic)
    (members : ∀ j : P.Index, ∃ ev : ∀ i, PacketEvaluation (P.member j).core (family.test i),
      (∀ i, ChartFrameBackgroundEvaluation X.extension X.packet.regular (ev i)) ∧
      ∀ i, (ev i).lift = (evaluation i).lift) :
    ∃ state : ι → PacketPathState X.packet.core, ∀ i,
      AtomicFrameCohortSeedState P (state i) ∧
      (state i).request = (X.packet.data.plan R).working ∧
      HEq ((state i).family.test ()) (family.test i) ∧
      ((state i).evaluation ()).lift = (evaluation i).lift := by
  obtain ⟨ev, ⟨bounds⟩, lift, bg⟩ :=
    X.packet.chart_bounds R ι family covers rooms evaluation backgrounds
  let state (i : ι) : PacketPathState X.packet.core :=
    ⟨(X.packet.data.plan R).working, family.reindex (fun _ : Unit => i),
      fun _ => ev i, bounds.reindex (fun _ : Unit => i)⟩
  refine ⟨state, fun i => ⟨?_, rfl, HEq.rfl, lift i⟩⟩
  refine ⟨⟨rooms i, half i, context i⟩, ⟨R, rfl⟩, bg i, ?_⟩
  intro j
  obtain ⟨E, hE, keep⟩ := members j
  exact ⟨E i, hE i, (keep i).trans (lift i).symm⟩

/-- The joint response retains the original lifts of the seeds and
the controlled chart rooms. Its common rate comparisons also
retain the seed interval after taking the maximum of the two anchors.
Source: `03-separation.tex:91–112`, `04-calculus.tex:46–77,108–133,245–313`. -/
theorem AtomicFrameCohort.seededResponse (P : AtomicFrameCohort X)
    (restrictions : PlannedResponseStartRestrictions X.packet.data)
    (R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point) {ι : Type}
    (family : ControlledPacketTests H.signature H.point (X.packet.data.plan R).working ι)
    (seed : ∀ i, PacketFlagEvaluation X.packet.core (family.test i))
    (covers : family.Covers (X.packet.data.plan R).comparisons)
    (room : ∀ i, ChartTestRooms X.extension (family.test i))
    (taylor : OrdinaryTaylorControl family (X.packet.data.plan R).working.taylorOrder) :
    ∃ N : FlagPacketResponse family seed,
      N.CoversSeedWindow ∧
      (∀ i, ChartTestRooms X.extension (N.family.test i)) ∧
      (∀ i, ChartFrameBackgroundEvaluation X.extension X.packet.regular (N.evaluation i)) ∧
      (∀ i, (N.family.test i).ordinary = (family.test i).ordinary) ∧
      (∀ i, (family.test i).workingAnchor ≤ (N.family.test i).workingAnchor) ∧
      Nonempty (OrdinaryTaylorControl N.family (X.packet.data.plan R).working.taylorOrder) ∧
      (∀ j : P.Index, ∃ ev : ∀ i, PacketEvaluation (P.member j).core (N.family.test i),
        (∀ i, ChartFrameBackgroundEvaluation X.extension X.packet.regular (ev i)) ∧
        ∀ i, (ev i).lift = (N.evaluation i).lift) ∧
      N.KeepsJoins := by
  let W := (X.packet.data.plan R).working
  have nativeRooms := ((atomicFrameCohort_testwiseRooms P).family_iff R ι family).2
    room
  let response := X.packet.data.planned_response R ι family covers nativeRooms seed
  obtain ⟨_, _, first⟩ := restrictions R ι family covers nativeRooms seed
  obtain ⟨window, responseRooms, background, members⟩ := P.response R ι family covers nativeRooms seed
  let start (i : ι) := max (response.family.test i).geometry.commonStart (family.test i).geometry.commonStart
  let anchor (i : ι) := max (response.family.test i).workingAnchor (family.test i).workingAnchor
  have backstep (i : ι) : start i = anchor i - W.backstep := by
    unfold start anchor
    rw [(response.family.test i).geometry_backstep, (family.test i).geometry_backstep]
    exact max_sub_sub_right _ _ _
  obtain ⟨Q⟩ := packet_start_restriction_proof X.packet.core W ι
    response.family response.evaluation response.bounds start anchor
    (fun _ => le_max_left _ _) (fun _ => le_max_left _ _) backstep
  let out := Q.controlled.family
  have roomCut (i : ι) (sign : Bool) (j : Fin H.scaleCount) :
      ((out.test i).geometry.room sign j).domain ⊆
        ((response.family.test i).geometry.room sign j).domain := by
    rw [(Q.controlled.tests i).domains]
    exact inter_subset_left
  have ordinary (i : ι) : (out.test i).ordinary = (family.test i).ordinary :=
    (Q.controlled.tests i).ordinary.trans (first i).ordinary
  have later (i : ι) : (family.test i).workingAnchor ≤ (out.test i).workingAnchor := by
    rw [(Q.controlled.tests i).anchor]
    exact le_max_right _ _
  have context (i : ι) : ChartTestRooms X.extension (out.test i) :=
    chartRooms_of_startRestriction _ _ _ _ (Q.controlled.tests i)
      (le_max_left _ _) (responseRooms i)
  have threshold : out.threshold = response.family.threshold := Q.controlled.threshold
  let N : FlagPacketResponse family seed := {
    family := out
    evaluation := Q.evaluation
    bounds := Q.differentiated.bounds
    same_inputs := by
      intro i
      have path := (Q.controlled.tests i).path.trans (first i).path
      unfold PacketTest.SameInputs
      rw [path, ordinary i]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    domain_subset := fun i sign j => (roomCut i sign j).trans (response.domain_subset i sign j)
    side_weight := fun i => (Q.controlled.tests i).sideWeight.trans (response.side_weight i)
    side_power := fun i => (Q.controlled.tests i).sidePower.trans (response.side_power i)
    epsilon := fun i j => ⟨(congrFun (Q.controlled.tests i).epsilon j).le.trans (response.epsilon i j).1,
      fun h => (congrFun (Q.controlled.tests i).epsilon j).trans ((response.epsilon i j).2 h)⟩
    contours := by
      intro i sign j u hu hprev
      have hstart : ((response.family.test i).geometry.room sign j).start < u := by
        rw [(out.test i).geometry.common_start sign j, (Q.controlled.tests i).start] at hu
        rw [(response.family.test i).geometry.common_start sign j]
        exact (le_max_left _ _).trans_lt hu
      obtain ⟨good, side⟩ := response.contours i sign j u hstart hprev
      have shape := (Q.controlled.tests i).rooms sign j
      exact ⟨⟨good.1.trans (congrFun shape.2.1 u).ge, fun hj => (congrFun shape.2.1 u).trans (good.2 hj)⟩,
        (congrFun shape.2.2.1 u).trans side⟩
    side_defining := fun i sign j z hz => by
      rw [(Q.controlled.tests i).sideDefining]
      exact response.side_defining i sign j z (roomCut i sign j hz)
    cutoff_overlap := by
      intro i c word z hz hseed
      have equality := congrFun (congrFun ((Q.agreement i).atom_jets (.cutoff c)) word) z
      refine equality.trans (response.cutoff_overlap i c word z ?_ hseed)
      simpa only [(Q.agreement i).cutoffDomains] using hz
    threshold := response.threshold
    threshold_expressions := response.threshold_expressions
    seed_coverage := by
      intro i z time
      rw [(Q.agreement i).domains, (Q.agreement i).backgroundRawDomains]
      exact PacketTest.coverAt_mono (Q.controlled.tests i).ownerRegion_subset
        (response.seed_coverage i z time)
    retained_threshold_expressions := by
      intro e he
      rw [threshold]
      exact response.retained_threshold_expressions e he
    family_threshold_expressions := by
      intro e he
      exact response.family_threshold_expressions e (threshold ▸ he)
    family_ready := by
      intro i u hu
      apply response.family_ready i u
      have path : (out.test i).path = (response.family.test i).path :=
        (Q.controlled.tests i).path
      change out.threshold.Ready (out.test i).path u at hu
      rwa [threshold, path] at hu
    family_logarithm := by
      intro i sign j z hz
      rw [ControlledResponse.determination_logarithm (Q.controlled.tests i).path
        (Q.controlled.tests i).determination sign j j z]
      exact response.family_logarithm i sign j z (roomCut i sign j hz)
    full_forward_ray := by
      intro i u hu hr sign
      rw [(Q.controlled.tests i).domains]
      refine ⟨response.full_forward_ray i u hu hr sign, ?_⟩
      change start i < u
      apply max_lt
      · have mem := response.full_forward_ray i u hu hr sign
        simpa only [(response.family.test i).geometry.common_start, Complex.ofReal_re] using mem.1
      · exact (family.test i).geometry_backstep.trans_lt hu
    lifts := fun i sign j => (congrFun (congrFun (Q.agreement i).lifts sign) j).trans
      (response.lifts i sign j) }
  have kept : N.CoversSeedWindow := by
    obtain ⟨J, provenance, retained⟩ := window
    refine ⟨J, provenance, ?_⟩
    intro i u time
    change (Q.controlled.family.test i).workingAnchor - W.backstep ≤ u
    rw [(Q.controlled.tests i).anchor]
    exact sub_le_iff_le_add.mpr (max_le
      (sub_le_iff_le_add.mp (retained i u time)) (sub_le_iff_le_add.mp time.1))
  refine ⟨N, kept, context, fun i => background_of_restriction (Q.controlled.tests i)
    (Q.agreement i) (background i), ordinary, later, ⟨?_⟩, ?_, ?_⟩
  · exact {
      constant := taylor.constant
      constant_positive := taylor.constant_positive
      smallJets := taylor.smallJets
      real_jet_bound := fun i j order ho u hu ha => by
        rw [ordinary i] at hu ⊢
        exact taylor.real_jet_bound i j order ho u hu
          ((sub_le_sub_right (later i) _).trans ha)
      positive_jet_small := fun L i j order hp ho u hu ha hw => by
        rw [ordinary i] at hu ⊢
        have path : (out.test i).path = (family.test i).path :=
          (Q.controlled.tests i).path.trans (first i).path
        rw [path] at hw
        exact taylor.positive_jet_small L i j order hp ho u hu
          ((sub_le_sub_right (later i) _).trans ha) hw
      comparison := fun i sign j l u v hv ha => by
        rw [ordinary i]
        exact taylor.comparison i sign j l u v (N.domain_subset i sign j hv)
          ((sub_le_sub_right (later i) _).trans ha) }
  · intro j
    obtain ⟨ev, bg, lifts⟩ := members j
    have restrict (i : ι) := packetEvaluation_startRestriction_exists (Q.controlled.tests i) (ev i)
    choose E agreement using restrict
    exact ⟨E, fun i => background_of_restriction (Q.controlled.tests i) (agreement i) (bg i),
      fun i => (agreement i).lifts.trans ((funext fun sign => funext fun j => lifts i sign j).trans
        (Q.agreement i).lifts.symm)⟩
  · have keep := X.packet.planned_keeps R ι family covers nativeRooms seed
    refine ⟨fun i j => (congrFun (Q.controlled.tests i).epsilon j).trans (keep.1 i j),
      fun i sign j u hu hprev => ?_⟩
    change ((out.test i).geometry.room sign j).start < u at hu
    have hstart : ((response.family.test i).geometry.room sign j).start < u := by
      rw [(out.test i).geometry.common_start sign j, (Q.controlled.tests i).start] at hu
      rw [(response.family.test i).geometry.common_start sign j]
      exact (le_max_left _ _).trans_lt hu
    exact (congrFun ((Q.controlled.tests i).rooms sign j).2.1 u).trans (keep.2 i sign j u hstart hprev)

#print axioms AtomicFrameCohort.seedState_continue
#print axioms AtomicFrameCohortSeedState.seeds
#print axioms AtomicFrameCohort.seedStates_of_family
#print axioms AtomicFrameCohort.seededResponse

end Hilbert16.RawPackets
