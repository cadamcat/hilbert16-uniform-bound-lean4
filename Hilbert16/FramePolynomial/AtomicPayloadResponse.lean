import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCenterPackages.Pending.PlannedStartRestrictionInstallation
import Hilbert16.FramePolynomial.AtomicPayloadContext
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadFromSeededFamily
import Hilbert16.FramePolynomial.PayloadReady
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.Pending.CutoffJetAgreement
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FramePolyPlanned
import Hilbert16.FramePolynomial.Pending.PayloadControlPlanFit
import Hilbert16.FramePolynomial.Pending.PayloadPlannedEstimates.Atoms
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.ResponseWindows
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Affine.Tests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.Source.AtomicFrameSeedContinuation
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
/-! # Admitted responses of an atomic framed polynomial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.RawPackets Hilbert16.RawPacketCovers
  Hilbert16.OneRateLayers Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates

private def frameRetypedTaylor {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {S Q : PacketRequest m n k b} {κ : Type}
    (tests : ControlledPacketTests F b (S.frameOverlay Q) κ)
    (control : OrdinaryTaylorControl tests Q.taylorOrder) :
    OrdinaryTaylorControl (frameTestsRetype (S := S) (Q := Q) tests) Q.taylorOrder :=
  control

private theorem frameTestsRetype_weaken_tests
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {S Q : PacketRequest m n k b} {κ : Type}
    (family : ControlledPacketTests F b Q κ) (refines : S.Refines Q) :
    (frameTestsRetype (S := S) (Q := Q)
      (family.weaken (PacketRequest.frameOverlay_refines_right refines) rfl)).test =
        family.test := by
  funext i
  refine AffineSupply.packetTest_eq rfl ?_ ?_ rfl
  · exact heq_of_eq ((family.test i).weaken_geometry_of_backstep
      (PacketRequest.frameOverlay_refines_right refines) rfl)
  · let test := family.test i
    change test.ordinary.weaken le_rfl = test.ordinary
    cases test
    rfl

private def frameOverlayTaylor
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {S Q : PacketRequest m n k b} {κ : Type} {M : ℕ}
    (family : ControlledPacketTests F b Q κ) (refines : S.Refines Q)
    (control : OrdinaryTaylorControl family M) :
    OrdinaryTaylorControl
      (family.weaken (PacketRequest.frameOverlay_refines_right refines) rfl) M where
  constant := control.constant
  constant_positive := control.constant_positive
  smallJets := control.smallJets
  real_jet_bound := control.real_jet_bound
  positive_jet_small := control.positive_jet_small
  comparison := fun i sign band j u v hz hf =>
    control.comparison i sign band j u v
      ((family.test i).weaken_domain_subset (PacketRequest.frameOverlay_refines_right refines) hz) hf

private def overlayFlagResponse {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {Base Target : PacketCore Tag F n b}
    {S Q : PacketRequest m n k b} {κ : Type}
    (tests : ControlledPacketTests F b (S.frameOverlay Q) κ)
    (seed : ∀ i, PacketFlagEvaluation Target (tests.test i))
    {flags : ∀ i, PacketFlagEvaluation Base ((frameTestsRetype (S := S) (Q := Q) tests).test i)}
    (response : FlagPacketResponse (frameTestsRetype (S := S) (Q := Q) tests) flags)
    (kept : response.CoversSeedWindow)
    (refines : S.Refines Q)
    (evaluation : ∀ i, PacketEvaluation Target
      ((response.family.weaken (PacketRequest.frameOverlay_refines_right refines) rfl).test i))
    (bounds : DifferentiatedPacketBounds
      (response.family.weaken (PacketRequest.frameOverlay_refines_right refines) rfl) evaluation)
    (cutoff : ∀ c : Target.Cutoff, ∀ r t, (Target.cutoff c).value r = (Target.cutoff c).value t)
    (firstBand : Target.firstBand = Base.firstBand)
    (lifts : ∀ i, (evaluation i).lift = (response.evaluation i).lift)
    (seedLifts : ∀ i, (flags i).lift = (seed i).lift) : FlagPacketResponse tests seed := by
  let family := response.family.weaken (PacketRequest.frameOverlay_refines_right refines) rfl
  have geometry (i : κ) : (family.test i).geometry = (response.family.test i).geometry :=
    (response.family.test i).weaken_geometry_of_backstep
      (PacketRequest.frameOverlay_refines_right refines) rfl
  have input (i : κ) : (family.test i).input = (tests.test i).input := by
    funext z
    exact ((response.same_inputs i).input_eq z).symm
  have interval := response.jointWindow kept bounds.threshold bounds.threshold_expressions
  exact {
    family := family
    evaluation := evaluation
    bounds := bounds
    same_inputs := response.same_inputs
    domain_subset := fun i sign j => by
      rw [geometry i]
      exact response.domain_subset i sign j
    side_weight := response.side_weight
    side_power := response.side_power
    epsilon := response.epsilon
    contours := fun i sign j u => by
      rw [geometry i]
      exact response.contours i sign j u
    side_defining := fun i sign j => by
      rw [geometry i]
      exact response.side_defining i sign j
    cutoff_overlap := fun i c word z here there =>
      cutoffJet_eq_of_value_eq (cutoff c) ((evaluation i).cutoff c) ((seed i).cutoff c)
        (input i) z here there word
    threshold := interval.choose
    threshold_expressions := interval.choose_spec.1
    seed_coverage := fun i z time => bounds.coverage i z (interval.choose_spec.2.2 i _ time)
    retained_threshold_expressions := response.retained_threshold_expressions
    family_threshold_expressions := response.family_threshold_expressions
    family_ready := response.family_ready
    family_logarithm := fun i sign j => by
      rw [geometry i]
      exact response.family_logarithm i sign j
    full_forward_ray := by
      intro i u anchor ready sign
      rw [firstBand, geometry i]
      exact response.full_forward_ray i u anchor (interval.choose_spec.2.1 i u ready) sign
    lifts := fun i sign j =>
      (congrFun (congrFun (lifts i) sign) j).trans
        ((response.lifts i sign j).trans (congrFun (congrFun (seedLifts i) sign) j)) }

/-- The overlay response keeps the angles and good contours its response keeps: the weakened geometry is the old
one. Source: `03-separation.tex:1211–1218`; `04-calculus.tex:528–537`. -/
private theorem overlayFlagResponse_keepsJoins {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {Base Target : PacketCore Tag F n b}
    {S Q : PacketRequest m n k b} {κ : Type}
    (tests : ControlledPacketTests F b (S.frameOverlay Q) κ)
    (seed : ∀ i, PacketFlagEvaluation Target (tests.test i))
    {flags : ∀ i, PacketFlagEvaluation Base ((frameTestsRetype (S := S) (Q := Q) tests).test i)}
    (response : FlagPacketResponse (frameTestsRetype (S := S) (Q := Q) tests) flags)
    (kept : response.CoversSeedWindow)
    (refines : S.Refines Q)
    (evaluation : ∀ i, PacketEvaluation Target
      ((response.family.weaken (PacketRequest.frameOverlay_refines_right refines) rfl).test i))
    (bounds : DifferentiatedPacketBounds
      (response.family.weaken (PacketRequest.frameOverlay_refines_right refines) rfl) evaluation)
    (cutoff : ∀ c : Target.Cutoff, ∀ r t, (Target.cutoff c).value r = (Target.cutoff c).value t)
    (firstBand : Target.firstBand = Base.firstBand)
    (lifts : ∀ i, (evaluation i).lift = (response.evaluation i).lift)
    (seedLifts : ∀ i, (flags i).lift = (seed i).lift) (keeps : response.KeepsJoins) :
    (overlayFlagResponse tests seed response kept refines evaluation bounds cutoff firstBand lifts
      seedLifts).KeepsJoins := by
  refine ⟨fun i j => keeps.1 i j, fun i sign j u hu hA => ?_⟩
  have geometry : ((response.family.weaken (PacketRequest.frameOverlay_refines_right refines) rfl).test i).geometry =
      (response.family.test i).geometry :=
    (response.family.test i).weaken_geometry_of_backstep (PacketRequest.frameOverlay_refines_right refines) rfl
  change (((response.family.weaken (PacketRequest.frameOverlay_refines_right refines) rfl).test i).geometry.room
    sign j).start < u at hu
  change (((response.family.weaken (PacketRequest.frameOverlay_refines_right refines) rfl).test i).geometry.room
    sign j).good u = _
  rw [geometry] at hu ⊢
  exact keeps.2 i sign j u hu hA

private def admittedPayloadResponse {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {R : PacketRequest m n k b} {κ : Type}
    (tests : ControlledPacketTests F b (D.plan R).working κ)
    (seed : ∀ i, PacketFlagEvaluation C (tests.test i))
    (rooms : PacketTest F n b (D.plan R).working → Prop)
    (admission : DatumEvaluationRooms C D) : Prop :=
  ∃ response : FlagPacketResponse tests seed,
    admission.accepts R κ response.family response.evaluation ∧
    (∀ i, rooms (response.family.test i)) ∧
    Nonempty (OrdinaryTaylorControl response.family (D.plan R).working.taylorOrder) ∧
    (∀ i, (response.family.test i).ordinary = (tests.test i).ordinary) ∧
    ∀ i, (tests.test i).workingAnchor ≤ (response.family.test i).workingAnchor

/-- Reading the flags of a polynomial test on the base core keeps their lifts. -/
private theorem frameFlagToBase_lift {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {A : PacketTuple C s} {p : PacketPolynomial s}
    {S Q : PacketRequest m n k b} {t : PacketTest F n b (S.frameOverlay Q)}
    (E : PacketFlagEvaluation (framePolyCore A p) t) :
    (frameFlagToBase (A := A) (p := p) (S := S) (Q := Q) E).lift = E.lift := by
  unfold frameFlagToBase
  rfl

/-- The flags of a payload test, read on the original context, have the lifts of the payload flags.
The two copies are composed: one comparison across both would compare the cores field by field. -/
theorem payloadFlagToBase_lift {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s)
    (Z : ItemDomainLists m n b) {S Q : PacketRequest m n k b}
    {t : PacketTest F n b (S.frameOverlay Q)}
    (E : PacketFlagEvaluation (framePolyPayloadCore A p Z) t) :
    (frameFlagToBase (A := A) (p := p) (S := S) (Q := Q)
      (PayloadPlannedEstimates.originalFlag A p Z E)).lift = E.lift :=
  (frameFlagToBase_lift (PayloadPlannedEstimates.originalFlag A p Z E)).trans
    (PayloadPlannedEstimates.originalFlag_lift A p Z E)

private theorem nonemptyTaylorAtOrder {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {κ : Type}
    (family : ControlledPacketTests F b R κ) {M N : ℕ} (order : M = N)
    (control : Nonempty (OrdinaryTaylorControl family M)) :
    Nonempty (OrdinaryTaylorControl family N) :=
  order ▸ control

variable {a n m extra s : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {presentation : TerminalAtomicPresentation T}
  {H : AtomicFrameChart presentation} {X : AtomicFrameContext H}

variable (P : AtomicFrameCohort X)

variable (hstates : ∀ h, ∃ Q : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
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
    (fun e => L.growthBound (index e)) L.contextGrowthBound)

local notation "Req" => PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point
local notation "D" => X.packet.data
local notation "Src" => atomicFramePayloadSource P

local notation "src" => (fun R => frameContextSourceRequest X.packet.core
  (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound R))
local notation "base" => framePolyPayloadContextRequest A p Z prepare src
local notation "Datum" => atomicFramePolyPayload_contextualData P hstates prepare refines W L prepareWords A index hindex p Z fit
local notation "Admission" => atomicFramePolyPayload_evaluations P hstates prepare refines W L prepareWords A index hindex p Z fit
local notation "Core" => framePolyPayloadCore A p Z

include hindex in
private theorem atomicFramePolyPayload_responseOnOverlay
    (restrictions : PlannedResponseStartRestrictions D)
    (K B : Req) (prepared : (prepare (src K)).Refines ((D).plan B).working)
    {κ : Type}
    (tests : ControlledPacketTests H.signature H.point
      (K.frameOverlay ((D).plan B).working) κ)
    (seed : ∀ i, PacketFlagEvaluation Core (tests.test i))
    (room : ∀ i, ChartTestRooms X.extension (tests.test i))
    (taylor : OrdinaryTaylorControl tests ((D).plan B).working.taylorOrder) :
    ∃ response : FlagPacketResponse tests seed,
      (let family := frameTestsRetype (S := K) (Q := ((D).plan B).working) response.family
       ∃ context : ∀ i, PacketEvaluation X.packet.core (family.test i),
         (∀ i, ChartFrameBackgroundEvaluation X.extension X.packet.regular (context i)) ∧
         (∀ i, (context i).lift = (response.evaluation i).lift) ∧
         ∀ j : P.Index, ∃ seed : ∀ i, PacketEvaluation (P.member j).core (family.test i),
           (∀ i, ChartFrameBackgroundEvaluation X.extension X.packet.regular (seed i)) ∧
           ∀ i, (seed i).lift = (context i).lift) ∧
      (∀ i, ChartTestRooms X.extension (response.family.test i)) ∧
      Nonempty (OrdinaryTaylorControl response.family ((D).plan B).working.taylorOrder) ∧
      (∀ i, (response.family.test i).ordinary = (tests.test i).ordinary) ∧
      ∀ i, (tests.test i).workingAnchor ≤ (response.family.test i).workingAnchor := by
  classical
  let O := ((D).plan B).working
  let family : ControlledPacketTests H.signature H.point O κ :=
    frameTestsRetype (S := K) (Q := O) tests
  let flags (i : κ) : PacketFlagEvaluation X.packet.core (family.test i) :=
    frameFlagToBase (A := A) (p := p) (S := K) (Q := O)
    (PayloadPlannedEstimates.originalFlag A p Z (seed i))
  have covers : family.Covers ((D).plan B).comparisons := by
    simp [ControlledPacketTests.Covers, X.comparisons]
  have rooms (i : κ) : ChartTestRooms X.extension (family.test i) := room i
  let taylorControl : OrdinaryTaylorControl family O.taylorOrder :=
    frameRetypedTaylor tests taylor
  obtain ⟨N, window, Nrooms, backgrounds, ordinary, anchor, ⟨control⟩, members, _⟩ :=
    P.seededResponse restrictions B family flags covers rooms taylorControl
  have seeds (x : Option P.Index) : ∃ ev : ∀ i, PacketEvaluation (Src x).core (N.family.test i),
      (∀ i, (Src x).Good O (N.family.test i) (ev i)) ∧ ∀ i, (ev i).lift = (N.evaluation i).lift := by
    cases x with
    | none => exact ⟨N.evaluation, fun i => ⟨backgrounds i, Nrooms i⟩, fun _ => rfl⟩
    | some j =>
      obtain ⟨ev, bg, lifts⟩ := members j
      exact ⟨ev, fun i => ⟨bg i, Nrooms i⟩, lifts⟩
  obtain ⟨refined, evaluation, ⟨bounds⟩, lifts, _⟩ :=
    framePolyPayload_of_seededFamily D Src prepare refines W L A index hindex p Z
      K O prepared ⟨B, rfl⟩ N.family N.evaluation seeds
  have cutoff (c : (Core).Cutoff) (r t : ((Core).cutoff c).Representative) :
      ((Core).cutoff c).value r = ((Core).cutoff c).value t := by
    rcases c with c | ⟨j, c⟩
    · exact L.context_cutoff_values c r t
    · have value := L.cutoff_values (index j)
      rw [hindex j] at value
      exact value c r t
  have firstBand : (Core).firstBand = X.packet.core.firstBand :=
    Fin.ext ((Core).firstBand_zero.trans X.packet.core.firstBand_zero.symm)
  have seedLifts (i : κ) : (flags i).lift = (seed i).lift :=
    payloadFlagToBase_lift A p Z (seed i)
  let response : FlagPacketResponse tests seed :=
    overlayFlagResponse (Base := X.packet.core) (Target := Core) (S := K) (Q := O)
      (κ := κ) tests seed (flags := flags) N window refined evaluation bounds cutoff
      firstBand lifts seedLifts
  have outputRooms (i : κ) : ChartTestRooms X.extension (response.family.test i) := by
    change ChartTestRooms X.extension
      ((N.family.test i).weaken (PacketRequest.frameOverlay_refines_right refined))
    unfold ChartTestRooms
    rw [(N.family.test i).weaken_geometry_of_backstep
      (PacketRequest.frameOverlay_refines_right refined) rfl]
    exact Nrooms i
  have outputTests :
      (frameTestsRetype (S := K) (Q := O) response.family).test = N.family.test :=
    frameTestsRetype_weaken_tests N.family refined
  let outputTaylor : OrdinaryTaylorControl response.family O.taylorOrder :=
    frameOverlayTaylor N.family refined control
  refine ⟨response, ?_, outputRooms, ⟨outputTaylor⟩, ordinary, anchor⟩
  dsimp only
  rw [outputTests]
  exact ⟨N.evaluation, backgrounds, fun i => (lifts i).symm, members⟩

/-- On the common response of the chart cohort, form the actual polynomial
payload, preserving the ordinary tests and the frame's band lifts.
The same original context and member evaluations witness admission.
Source: 03-separation.tex:91–112,149–204; 04-calculus.tex:46–77,95–122,245–313. -/
theorem atomicFramePolyPayload_controlledResponse
    (restrictions : PlannedResponseStartRestrictions D)
    (R : Req) {κ : Type}
    (tests : ControlledPacketTests H.signature H.point ((Datum).plan R).working κ)
    (seed : ∀ i, PacketFlagEvaluation Core (tests.test i))
    (_covers : tests.Covers ((Datum).plan R).comparisons)
    (room : ∀ i, ChartTestRooms X.extension (tests.test i))
    (taylor : OrdinaryTaylorControl tests ((Datum).plan R).working.taylorOrder) :
    admittedPayloadResponse (C := Core) (R := R)
      tests seed (ChartTestRooms X.extension) Admission := by
  let K := (framePolyPayloadControlPlan A p Z R).working
  let B := base R
  let O := ((D).plan B).working
  have working_eq : ((Datum).plan R).working = K.frameOverlay O :=
    atomicFramePolyPayload_working_eq P hstates prepare refines W L prepareWords A index hindex p Z fit R
  have order_eq : ((Datum).plan R).working.taylorOrder = O.taylorOrder := calc
    _ = (K.frameOverlay O).taylorOrder := congrArg (fun Q : Req => Q.taylorOrder) working_eq
    _ = _ := rfl
  have backstep_eq : ((Datum).plan R).working.backstep = O.backstep := calc
    _ = (K.frameOverlay O).backstep := congrArg (fun Q : Req => Q.backstep) working_eq
    _ = _ := rfl
  have prepared : (prepare (src K)).Refines O :=
    (framePolyBase_refines prepare (src K) R).trans ((D).plan B).refines
  let overlayTests : ControlledPacketTests H.signature H.point (K.frameOverlay O) κ := tests
  let overlaySeed (i : κ) : PacketFlagEvaluation Core (overlayTests.test i) := seed i
  let inputTaylor : OrdinaryTaylorControl overlayTests O.taylorOrder :=
    Eq.mp (congrArg (fun order => OrdinaryTaylorControl overlayTests order) order_eq) taylor
  obtain ⟨response, accepted, rooms, ⟨control⟩, ordinary, anchor⟩ :=
    atomicFramePolyPayload_responseOnOverlay P prepare refines W L A index hindex p Z
      restrictions K B prepared overlayTests overlaySeed room inputTaylor
  have outputTaylor : Nonempty (OrdinaryTaylorControl response.family ((Datum).plan R).working.taylorOrder) :=
    nonemptyTaylorAtOrder (R := K.frameOverlay O) response.family
      (M := O.taylorOrder) (N := ((Datum).plan R).working.taylorOrder) order_eq.symm ⟨control⟩
  have forwardOnOverlay (i : κ) (u : ℝ)
      (forward : (response.family.test i).workingAnchor - ((Datum).plan R).working.backstep ≤ u) :
      (response.family.test i).workingAnchor - O.backstep ≤ u :=
    Eq.mp (congrArg (fun a : ℝ => (response.family.test i).workingAnchor - a ≤ u) backstep_eq) forward
  unfold admittedPayloadResponse
  refine ⟨response, ?_, ?_, ?_, ?_, ?_⟩
  · exact accepted
  · intro i
    have supplied := rooms i
    unfold ChartTestRooms at supplied ⊢
    exact supplied
  · obtain ⟨data⟩ := outputTaylor
    refine ⟨?_⟩
    unfold OrdinaryTaylorControl
    refine ⟨data.constant, data.constant_positive, data.smallJets, ?_, ?_, ?_⟩
    · intro i j a ha u hu forward
      exact data.real_jet_bound i j a ha u hu (forwardOnOverlay i u forward)
    · intro L i j a positive ha u hu forward
      exact data.positive_jet_small L i j a positive ha u hu (forwardOnOverlay i u forward)
    · intro i sign band j u v hz forward
      exact data.comparison i sign band j u v hz (forwardOnOverlay i u forward)
  · intro i
    exact ordinary i
  · intro i
    exact anchor i

include hindex in
private theorem atomicFramePolyPayload_responseOnOverlay_receipt
    (restrictions : PlannedResponseStartRestrictions D)
    (K B : Req) (prepared : (prepare (src K)).Refines ((D).plan B).working)
    {κ : Type}
    (tests : ControlledPacketTests H.signature H.point
      (K.frameOverlay ((D).plan B).working) κ)
    (seed : ∀ i, PacketFlagEvaluation Core (tests.test i))
    (room : ∀ i, ChartTestRooms X.extension (tests.test i))
    (taylor : OrdinaryTaylorControl tests ((D).plan B).working.taylorOrder) :
    ∃ response : FlagPacketResponse tests seed,
      (let family := frameTestsRetype (S := K) (Q := ((D).plan B).working) response.family
       ∃ context : ∀ i, PacketEvaluation X.packet.core (family.test i),
         (∀ i, ChartFrameBackgroundEvaluation X.extension X.packet.regular (context i)) ∧
         (∀ i, (context i).lift = (response.evaluation i).lift) ∧
         ∀ j : P.Index, ∃ seed : ∀ i, PacketEvaluation (P.member j).core (family.test i),
           (∀ i, ChartFrameBackgroundEvaluation X.extension X.packet.regular (seed i)) ∧
           ∀ i, (seed i).lift = (context i).lift) ∧
      (∀ i, ChartTestRooms X.extension (response.family.test i)) ∧
      Nonempty (OrdinaryTaylorControl response.family ((D).plan B).working.taylorOrder) ∧
      (∀ i, (response.family.test i).ordinary = (tests.test i).ordinary) ∧
      (∀ i, (tests.test i).workingAnchor ≤ (response.family.test i).workingAnchor) ∧
      (∀ t ht, (response.bounds.transition t ht).truncation =
        sourcePrefixTruncation (framePolyCore A p).tree t.sign t.band t.prefixValues t.budget) ∧
      (∀ l sign j t ht matchAt, (response.bounds.background_transition l sign j t ht matchAt).truncation =
        sourcePrefixTruncation ((framePolyCore A p).backgroundAtlas l).tree sign j 0 t.budget) ∧
      (∀ J : Req, J.Refines (K.frameOverlay ((D).plan B).working) →
        PacketLabelGrowth response.family response.evaluation J
          (framePolyGrowthBound A p (fun e => L.growthBound (index e)) L.contextGrowthBound J)) ∧
      response.KeepsJoins := by
  classical
  let O := ((D).plan B).working
  let family : ControlledPacketTests H.signature H.point O κ :=
    frameTestsRetype (S := K) (Q := O) tests
  let flags (i : κ) : PacketFlagEvaluation X.packet.core (family.test i) :=
    frameFlagToBase (A := A) (p := p) (S := K) (Q := O)
    (PayloadPlannedEstimates.originalFlag A p Z (seed i))
  have covers : family.Covers ((D).plan B).comparisons := by
    simp [ControlledPacketTests.Covers, X.comparisons]
  have rooms (i : κ) : ChartTestRooms X.extension (family.test i) := room i
  let taylorControl : OrdinaryTaylorControl family O.taylorOrder :=
    frameRetypedTaylor tests taylor
  obtain ⟨N, window, Nrooms, backgrounds, ordinary, anchor, ⟨control⟩, members, keepsN⟩ :=
    P.seededResponse restrictions B family flags covers rooms taylorControl
  have seeds (x : Option P.Index) : ∃ ev : ∀ i, PacketEvaluation (Src x).core (N.family.test i),
      (∀ i, (Src x).Good O (N.family.test i) (ev i)) ∧ ∀ i, (ev i).lift = (N.evaluation i).lift := by
    cases x with
    | none => exact ⟨N.evaluation, fun i => ⟨backgrounds i, Nrooms i⟩, fun _ => rfl⟩
    | some j =>
      obtain ⟨ev, bg, lifts⟩ := members j
      exact ⟨ev, fun i => ⟨bg i, Nrooms i⟩, lifts⟩
  obtain ⟨refined, evaluation, bounds, hcut, hbg, lifts, growth⟩ :=
    framePolyPayload_of_seededFamily_cuts D Src prepare refines W L A index hindex p Z
      K O prepared ⟨B, rfl⟩ N.family N.evaluation seeds
  have cutoff (c : (Core).Cutoff) (r t : ((Core).cutoff c).Representative) :
      ((Core).cutoff c).value r = ((Core).cutoff c).value t := by
    rcases c with c | ⟨j, c⟩
    · exact L.context_cutoff_values c r t
    · have value := L.cutoff_values (index j)
      rw [hindex j] at value
      exact value c r t
  have firstBand : (Core).firstBand = X.packet.core.firstBand :=
    Fin.ext ((Core).firstBand_zero.trans X.packet.core.firstBand_zero.symm)
  have seedLifts (i : κ) : (flags i).lift = (seed i).lift :=
    payloadFlagToBase_lift A p Z (seed i)
  let response : FlagPacketResponse tests seed :=
    overlayFlagResponse (Base := X.packet.core) (Target := Core) (S := K) (Q := O)
      (κ := κ) tests seed (flags := flags) N window refined evaluation bounds cutoff
      firstBand lifts seedLifts
  have outputRooms (i : κ) : ChartTestRooms X.extension (response.family.test i) := by
    change ChartTestRooms X.extension
      ((N.family.test i).weaken (PacketRequest.frameOverlay_refines_right refined))
    unfold ChartTestRooms
    rw [(N.family.test i).weaken_geometry_of_backstep
      (PacketRequest.frameOverlay_refines_right refined) rfl]
    exact Nrooms i
  have outputTests :
      (frameTestsRetype (S := K) (Q := O) response.family).test = N.family.test :=
    frameTestsRetype_weaken_tests N.family refined
  let outputTaylor : OrdinaryTaylorControl response.family O.taylorOrder :=
    frameOverlayTaylor N.family refined control
  refine ⟨response, ?_, outputRooms, ⟨outputTaylor⟩, ordinary, anchor, hcut, hbg, growth,
    overlayFlagResponse_keepsJoins (Base := X.packet.core) (Target := Core) (S := K) (Q := O)
      (κ := κ) tests seed (flags := flags) N window refined evaluation bounds cutoff
      firstBand lifts seedLifts keepsN⟩
  dsimp only
  rw [outputTests]
  exact ⟨N.evaluation, backgrounds, fun i => (lifts i).symm, members⟩

/-- The admitted payload response of `atomicFramePolyPayload_controlledResponse`
can be chosen with bounds that keep both planned cut lists of the payload plan,
and with request-level growth at every growth extension of the request, as the
planned payload responses do (`framePolyPayloadPlannedEstimates_exists`).
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:46–77,95–122,245–313. -/
theorem atomicFramePolyPayload_controlledResponse_receipt
    (restrictions : PlannedResponseStartRestrictions D)
    (R : Req) {κ : Type}
    (tests : ControlledPacketTests H.signature H.point ((Datum).plan R).working κ)
    (seed : ∀ i, PacketFlagEvaluation Core (tests.test i))
    (_covers : tests.Covers ((Datum).plan R).comparisons)
    (room : ∀ i, ChartTestRooms X.extension (tests.test i))
    (taylor : OrdinaryTaylorControl tests ((Datum).plan R).working.taylorOrder) :
    ∃ response : FlagPacketResponse tests seed,
      (Admission).accepts R κ response.family response.evaluation ∧
      (∀ i, ChartTestRooms X.extension (response.family.test i)) ∧
      Nonempty (OrdinaryTaylorControl response.family ((Datum).plan R).working.taylorOrder) ∧
      (∀ i, (response.family.test i).ordinary = (tests.test i).ordinary) ∧
      (∀ i, (tests.test i).workingAnchor ≤ (response.family.test i).workingAnchor) ∧
      Hilbert16.InversePackets.DatumEstimates.PlannedCuts ((Datum).plan R) response ∧
      (∀ J : Req, J.GrowthExtension R →
        PacketLabelGrowth response.family response.evaluation J
          ((Datum).uniform_forward_anchors.growthBound J)) ∧
      response.KeepsJoins := by
  let K := (framePolyPayloadControlPlan A p Z R).working
  let B := base R
  let O := ((D).plan B).working
  have order_eq : ((Datum).plan R).working.taylorOrder = O.taylorOrder := calc
    _ = (K.frameOverlay O).taylorOrder := congrArg (fun Q : Req => Q.taylorOrder)
      (atomicFramePolyPayload_working_eq P hstates prepare refines W L prepareWords A index hindex p Z fit R)
    _ = _ := rfl
  have backstep_eq : ((Datum).plan R).working.backstep = O.backstep := calc
    _ = (K.frameOverlay O).backstep := congrArg (fun Q : Req => Q.backstep)
      (atomicFramePolyPayload_working_eq P hstates prepare refines W L prepareWords A index hindex p Z fit R)
    _ = _ := rfl
  have prepared : (prepare (src K)).Refines O :=
    (framePolyBase_refines prepare (src K) R).trans ((D).plan B).refines
  let overlayTests : ControlledPacketTests H.signature H.point (K.frameOverlay O) κ := tests
  let overlaySeed (i : κ) : PacketFlagEvaluation Core (overlayTests.test i) := seed i
  let inputTaylor : OrdinaryTaylorControl overlayTests O.taylorOrder :=
    Eq.mp (congrArg (fun order => OrdinaryTaylorControl overlayTests order) order_eq) taylor
  obtain ⟨response, accepted, rooms, ⟨control⟩, ordinary, anchor, hcut, hbg, growth, keeps⟩ :=
    atomicFramePolyPayload_responseOnOverlay_receipt P prepare refines W L A index hindex p Z
      restrictions K B prepared overlayTests overlaySeed room inputTaylor
  have outputTaylor : Nonempty (OrdinaryTaylorControl response.family ((Datum).plan R).working.taylorOrder) :=
    nonemptyTaylorAtOrder (R := K.frameOverlay O) response.family
      (M := O.taylorOrder) (N := ((Datum).plan R).working.taylorOrder) order_eq.symm ⟨control⟩
  have forwardOnOverlay (i : κ) (u : ℝ)
      (forward : (response.family.test i).workingAnchor - ((Datum).plan R).working.backstep ≤ u) :
      (response.family.test i).workingAnchor - O.backstep ≤ u :=
    Eq.mp (congrArg (fun a : ℝ => (response.family.test i).workingAnchor - a ≤ u) backstep_eq) forward
  refine ⟨response, accepted, ?_, ?_, ordinary, anchor, ⟨?_, ?_⟩, ?_, keeps⟩
  · intro i
    have supplied := rooms i
    unfold ChartTestRooms at supplied ⊢
    exact supplied
  · obtain ⟨data⟩ := outputTaylor
    refine ⟨?_⟩
    unfold OrdinaryTaylorControl
    refine ⟨data.constant, data.constant_positive, data.smallJets, ?_, ?_, ?_⟩
    · intro i j a ha u hu forward
      exact data.real_jet_bound i j a ha u hu (forwardOnOverlay i u forward)
    · intro L i j a positive ha u hu forward
      exact data.positive_jet_small L i j a positive ha u hu (forwardOnOverlay i u forward)
    · intro i sign band j u v hz forward
      exact data.comparison i sign band j u v hz (forwardOnOverlay i u forward)
  · intro t ht
    exact hcut t ht
  · intro l sign j t ht matchAt
    exact hbg l sign j t ht matchAt
  · intro J hJ
    exact growth J (hJ.refines.trans ((Datum).plan R).refines)

#print axioms atomicFramePolyPayload_responseOnOverlay
#print axioms atomicFramePolyPayload_responseOnOverlay_receipt
#print axioms atomicFramePolyPayload_controlledResponse
#print axioms atomicFramePolyPayload_controlledResponse_receipt

end Hilbert16.FramePolynomial
