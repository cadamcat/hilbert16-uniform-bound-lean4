import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.RetargetedSourceEvaluations
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GrowthTransportShape
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.Pending.LaterWordJoinLoose
import Hilbert16.Blueprint.Pending.OverlayLaterStep
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ExponentialSamples
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.TransferAlgebra
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.Pending.OverlayMonoLeft
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.ForwardGrowth
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Inputs
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.MapLaw
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.MapSamples
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Readiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.RequestUnion
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolyPlannedEstimates
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolyBounds
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.PacketCalculus.PolyRawInput
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.SourceDemand.CanonicalRequests
import Hilbert16.PacketCalculus.SourceDemand.CapSensitivity
import Hilbert16.PacketCalculus.SourceDemand.Pending.RestrictCapsGrowthExtension
import Hilbert16.PacketCalculus.SourceDemand.Pending.RestrictCapsRefines
import Hilbert16.PacketCalculus.SourceDemand.Pending.RestrictCapsSelf
import Hilbert16.PacketCalculus.SourceDemand.Pending.UniformCapsGrowthExtension
import Hilbert16.PacketCalculus.SourceDemand.PolynomialPlan
import Hilbert16.PacketCalculus.SourceDemand.PolynomialRequests
import Hilbert16.PacketCalculus.SourceDemand.PolynomialSeeds
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-! # Polynomial continuation on its specified source datum

All preparation, lifts, and uniform anchors use the same supplied source
packet data throughout the finite polynomial construction.
Source: `03-separation.tex:91–112,1211–1218`, `04-calculus.tex:95–109,223–241,245–313`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial.ExplicitSource

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply

/-- The selected data before polynomial preparation. -/
structure SourceDatum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) where
  data : PacketData C
  path : RoomComplexPathSupply C data
  starts : CertifiedFamilyStartRestrictions data.uniform_forward_anchors
  rebases : CertifiedFamilyRebaseDomains data.uniform_forward_anchors
  growth : AvailabilityLabelGrowth data.availability data.uniform_forward_anchors.growthBound

section SourceReadiness

open Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial (mapping)

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceDemand Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} (X : PacketTuple C s)
  (maps : ∀ i, LooseEvaluationMap C (X.core i)) (p : PacketPolynomial s) (sourceDatum : SourceDatum C)
  (reads : ∀ i, PreparationReadsWords (maps i).prepare)

/-- The selected source datum equips the exact polynomial core at
its captured base requests. Source: `04-calculus.tex:223–241,245–313`. -/
def datum : PacketData (polyOrdinaryTerminalCore X p) :=
  polyOrdinaryPacketData X maps p sourceDatum.data reads

def demand (R : PacketRequest m n k b) :=
  polyCapturedBaseRequest X maps p sourceDatum.data R

def raised (R : PacketRequest m n k b) :=
  polyRaised X maps p sourceDatum.data (withUniformCaps R 1 zero_lt_one)

abbrev sourcePlan (R : PacketRequest m n k b) := sourceDatum.data.plan (demand X maps p sourceDatum R)
abbrev plan (R : PacketRequest m n k b) := polyCapturedPreparedPlan X maps p sourceDatum.data R

theorem prepared (R : PacketRequest m n k b) :
    ((mapping X maps p).prepare (raised X maps p sourceDatum R)).Refines (sourcePlan X maps p sourceDatum R).working := by
  unfold mapping raised
  rw [polyRaisedPrep_eq]
  exact (restrictCaps_refines_self _ R.maximumJoinEpsilon R.maximumJoinEpsilon_positive).trans
    (sourcePlan X maps p sourceDatum R).refines

theorem to_source (R : PacketRequest m n k b) :
    (plan X maps p sourceDatum R).working.Refines (sourcePlan X maps p sourceDatum R).working := by
  let S := raised X maps p sourceDatum R
  change (S.overlay (sourcePlan X maps p sourceDatum R).working).Refines (sourcePlan X maps p sourceDatum R).working
  exact PacketRequest.overlay_refines_right
    (((mapping X maps p).refines S).trans (prepared X maps p sourceDatum R))

theorem input_refines (R : PacketRequest m n k b) :
    R.Refines (demand X maps p sourceDatum R) := by
  let U := withUniformCaps R 1 zero_lt_one
  have more := ((mapping X maps p).refines _).trans
    (polyPrepared_growthExtension_base X maps p sourceDatum.data U).refines
  exact (polyCapturedControlPlan X p sourceDatum.data R).refines.trans
    (restrictCaps_refines more R.maximumJoinEpsilon R.maximumJoinEpsilon_positive)

theorem input_controls (R : PacketRequest m n k b) :
    (demand X maps p sourceDatum R).retainedJoins = R.retainedJoins ∧
    (demand X maps p sourceDatum R).angularBufferPowers = R.angularBufferPowers ∧
    (demand X maps p sourceDatum R).safeIntervalLength = R.safeIntervalLength ∧
    (demand X maps p sourceDatum R).collarWindowConstant = R.collarWindowConstant := by
  have h := polyPrepared_controlsLoose X maps p sourceDatum.data
    (withUniformCaps R 1 zero_lt_one)
  exact ⟨h.retainedJoins,h.angularBufferPowers,h.safeIntervalLength,h.collarWindowConstant⟩

/-- The selected source is ready for all its finite uses before
choosing the controlled family. Source: `04-calculus.tex:46–77,223–241,288–313`. -/
def ready (R Q : PacketRequest m n k b) : Prop :=
  R.Refines Q ∧ sourceDatum.path.ready (demand X maps p sourceDatum R) Q

theorem ready_exists (R : PacketRequest m n k b) : ∃ Q, ready X maps p sourceDatum R Q := by
  let V := sourceDatum.path
  obtain ⟨Q,h⟩ := V.ready_exists (demand X maps p sourceDatum R)
  have he := (V.ready_input_joins _ Q h).trans (input_controls X maps p sourceDatum R).1
  exact ⟨finiteRequestUnion Q R,finiteRequestUnion_refines_right Q R,
    V.ready_union_left (demand X maps p sourceDatum R) Q R h he.ge⟩

theorem source_ready {R Q : PacketRequest m n k b} (h : ready X maps p sourceDatum R Q) :
    sourceDatum.path.ready (demand X maps p sourceDatum R) (demand X maps p sourceDatum Q) := by
  obtain ⟨joins,buffer,interval,window⟩ := input_controls X maps p sourceDatum Q
  exact sourceDatum.path.ready_enlarge _ _ _ h.2 (input_refines X maps p sourceDatum Q)
    joins (fun p hp => buffer.symm ▸ hp) interval.le window.symm.le

theorem ready_plan {R Q : PacketRequest m n k b} (h : ready X maps p sourceDatum R Q) :
    let D := datum X maps p sourceDatum reads
    R.Refines (D.plan Q).working ∧
    (D.plan Q).working.retainedJoins = R.retainedJoins ∧
    (∀ p ∈ R.angularBufferPowers, p ∈ (D.plan Q).working.angularBufferPowers) ∧
    (D.plan Q).working.safeIntervalLength ≤ R.safeIntervalLength ∧
    R.collarWindowConstant ≤ (D.plan Q).working.collarWindowConstant ∧
    D.coherenceOrder ≤ (D.plan Q).working.jetOrder ∧ PlannedOutputControls D R Q := by
  let V := sourceDatum.path
  have input := source_ready X maps p sourceDatum h
  obtain ⟨joins,buffer,interval,window⟩ := input_controls X maps p sourceDatum R
  exact ⟨h.1.trans (plan X maps p sourceDatum Q).refines,(V.retained_joins _ _ input).trans joins,
    fun p hp => V.buffer_requests _ _ input p (buffer.symm ▸ hp),
    (V.safe_interval _ _ input).trans interval.le,
    window.symm.le.trans (V.collar_window _ _ input),V.order _ _ input,
    V.planned (demand X maps p sourceDatum R) Q h.2⟩

end SourceReadiness

section SourceResponse

open Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial (mapping)

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceDemand Hilbert16.InversePackets.DatumEstimates
open private sameCut_family from
  Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} (X : PacketTuple C s)
  (maps : ∀ i, LooseEvaluationMap C (X.core i)) (p : PacketPolynomial s) (sourceDatum : SourceDatum C)
  (reads : ∀ i, PreparationReadsWords (maps i).prepare)

def rooms : SupplyRooms (polyOrdinaryTerminalCore X p) (datum X maps p sourceDatum reads) :=
  polynomialDatumRooms X maps p sourceDatum.data reads sourceDatum.path.rooms

def evaluate (R : PacketRequest m n k b) {t : PacketTest F n b (sourcePlan X maps p sourceDatum R).working}
    (E : PacketEvaluation C t) :
    PacketEvaluation (polyOrdinaryTerminalCore X p) (t.weaken (to_source X maps p sourceDatum R)) :=
  (mapping X maps p).evaluateOverlay (prepared X maps p sourceDatum R) E

def admission : DatumEvaluationRooms (polyOrdinaryTerminalCore X p) (datum X maps p sourceDatum reads) where
  accepts R ι A V :=
    ∃ (tests : ControlledPacketTests F b (sourcePlan X maps p sourceDatum R).working ι)
      (source : ∀ q, PacketEvaluation C (tests.test q)),
      sourceDatum.path.evaluations.accepts (demand X maps p sourceDatum R) ι tests source ∧
      A = tests.weaken (to_source X maps p sourceDatum R) rfl ∧
      HEq V (fun q => evaluate X maps p sourceDatum R (source q))

section Response

variable (R : PacketRequest m n k b) {ι : Type}
  {A : ControlledPacketTests F b (sourcePlan X maps p sourceDatum R).working ι}
  {seed : ∀ q, PacketFlagEvaluation C (A.test q)}
  (O : FlagPacketResponse A seed)

def HasGrowth : Prop :=
  ∀ L, L.GrowthExtension (demand X maps p sourceDatum R) →
    PacketLabelGrowth O.family O.evaluation L (sourceDatum.data.uniform_forward_anchors.growthBound L)

/-- Restore the growth shape of the original request after
restricting the numerical caps at the captured source.
Source: `03-separation.tex:91–112`, `04-calculus.tex:245–313`. -/
theorem source_growth (g : HasGrowth X maps p sourceDatum R O)
    {U : PacketRequest m n k b}
    (ext : U.GrowthExtension (polyBaseDemandCapture X maps
      p sourceDatum.data R)) :
    PacketLabelGrowth O.family O.evaluation U (sourceDatum.data.uniform_forward_anchors.growthBound U) := by
  let J := restrictCaps U R.maximumJoinEpsilon R.maximumJoinEpsilon_positive
  have grow := g J (restrictCaps_growthExtension ext R.maximumJoinEpsilon
    R.maximumJoinEpsilon_positive)
  rw [sourceDatum.data.uniform_forward_anchors.growthBound_sameShape J U ⟨rfl,rfl,rfl,rfl⟩] at grow
  exact PacketLabelGrowth.of_sameShape (L := U) (L' := J) ⟨rfl,rfl,rfl,rfl⟩ grow

theorem response_growth (g : HasGrowth X maps p sourceDatum R O)
    (L : PacketRequest m n k b) (h : L.GrowthExtension R) :
    PacketLabelGrowth (O.family.weaken (to_source X maps p sourceDatum R) rfl)
      (fun q => evaluate X maps p sourceDatum R (O.evaluation q)) L
      ((datum X maps p sourceDatum reads).uniform_forward_anchors.growthBound L) := by
  let U := withUniformCaps R 1 zero_lt_one
  let Y := withUniformCaps L 1 zero_lt_one
  let M := mapping X maps p
  let S := raised X maps p sourceDatum R
  have ext : Y.GrowthExtension S := (withUniformCaps_growthExtension h 1 zero_lt_one).trans
    (polyRaised_growthExtension (A := X) (evalMap := maps) (p := p)
      (D := sourceDatum.data) U)
  have pay : (M.prepare Y).GrowthExtension
      (polyBaseDemandCapture X maps p sourceDatum.data R) := by
    have le := M.prepare_growthExtension Y S ext
    unfold M mapping S raised at le
    rw [polyRaisedPrep_eq] at le
    exact le
  have growth := M.growthOfBase ι S _ (prepared X maps p sourceDatum R) O.family O.evaluation Y
    (sourceDatum.data.uniform_forward_anchors.growthBound (M.prepare Y)) ext
    (source_growth X maps p sourceDatum R O g pay)
  have same := PacketRequest.transport_sameShape M.growthControlInvariant
    sourceDatum.data.uniform_forward_anchors.growthBound_sameShape Y L ⟨rfl,rfl,rfl,rfl⟩
  rw [same] at growth
  exact PacketLabelGrowth.of_sameShape (L := L) (L' := Y) ⟨rfl,rfl,rfl,rfl⟩ growth

/-- Both cuts come from the corresponding fixed plans. The
original response supplies all background bounds even at the
zero and constant labels. Source: `03-separation.tex:132–147`,
`04-calculus.tex:95–109,245–313`. -/
theorem response_bounds (g : HasGrowth X maps p sourceDatum R O) (cuts : PlannedCuts (sourcePlan X maps p sourceDatum R) O) :
    ∃ B : DifferentiatedPacketBounds (O.family.weaken (to_source X maps p sourceDatum R) rfl)
      (fun q => evaluate X maps p sourceDatum R (O.evaluation q)),
      (∀ t ht, (B.transition t ht).truncation = (plan X maps p sourceDatum R).truncation t ht) ∧
      ∀ l s j t ht matchAt, (B.background_transition l s j t ht matchAt).truncation =
        (plan X maps p sourceDatum R).backgroundTruncation l s j t ht matchAt := by
  let U := withUniformCaps R 1 zero_lt_one
  let M := mapping X maps p
  let S := raised X maps p sourceDatum R
  let K := sourceDatum.data.uniform_forward_anchors.growthBound
    (polyPrep X maps p sourceDatum.data U)
  have enough : PacketLabelGrowth O.family O.evaluation (M.prepare S) K := by
    unfold M mapping S raised
    rw [polyRaisedPrep_eq]
    exact PacketLabelGrowth.raiseSideWeight
      (source_growth X maps p sourceDatum R O g
        (polyPrepared_growthExtension_base X maps p sourceDatum.data U))
  have side : M.sideNeed S K ≤ S.minimumSideWeight := by
    change M.sideNeed ((polySrc X p sourceDatum.data U).raiseSideWeight
      (polyRaise X maps p sourceDatum.data U)) K ≤
      max _ (polyRaise X maps p sourceDatum.data U)
    rw [M.sideNeed_raiseSideWeight]
    exact le_max_right _ _
  let pay := prepared X maps p sourceDatum R
  let data := Classical.choice (polyRawInput_exists (polySourceTuple X maps)
    p pay ι O.family O.evaluation O.bounds K enough side)
  refine ⟨polyDifferentiatedBoundsOfBase X maps p pay ι
    O.family O.evaluation O.bounds data,fun _ _ => rfl,?_⟩
  intro l s j t ht matchAt
  exact cuts.2 l s j t ((to_source X maps p sourceDatum R).2.2.2.2.2.2.1 t ht) matchAt

end Response

/-- The chart's own continuation supplies the selected family,
its ordinary tests and its retained determinations. Evaluate the
polynomial on that same family; the response keeps the joins as the chart's response does.
Source: `04-calculus.tex:46–77,95–109,223–241,245–313`. -/
theorem controlled (R Q : PacketRequest m n k b) (h : ready X maps p sourceDatum R Q)
    (ι : Type) (A : ControlledPacketTests F b (plan X maps p sourceDatum Q).working ι)
    (seed : ∀ q, PacketFlagEvaluation (polyOrdinaryTerminalCore X p) (A.test q))
    (covers : A.Covers (plan X maps p sourceDatum Q).comparisons)
    (selected : (rooms X maps p sourceDatum reads).familyRoom Q ι A)
    (taylor : OrdinaryTaylorControl A (plan X maps p sourceDatum Q).working.taylorOrder) :
    ∃ B : FlagPacketResponse A seed,
      (admission X maps p sourceDatum reads).accepts Q ι B.family B.evaluation ∧
      (rooms X maps p sourceDatum reads).familyRoom Q ι B.family ∧
      Nonempty (OrdinaryTaylorControl B.family (plan X maps p sourceDatum Q).working.taylorOrder) ∧
      (∀ j, (B.family.test j).ordinary = (A.test j).ordinary) ∧
      (∀ j, (A.test j).workingAnchor ≤ (B.family.test j).workingAnchor) ∧
      PlannedCuts (plan X maps p sourceDatum Q) B ∧
      (∀ L, L.GrowthExtension Q → PacketLabelGrowth B.family B.evaluation L
        ((datum X maps p sourceDatum reads).uniform_forward_anchors.growthBound L)) ∧ B.KeepsJoins := by
  let tests : ControlledPacketTests F b (sourcePlan X maps p sourceDatum Q).working ι := polyTestsRetype A
  let flags := polynomialSeedToBase (A := X) (p := p) A seed
  obtain ⟨O,accepted,inRoom,jets,ordinary,anchors,cuts,g⟩ :=
    sourceDatum.path.controlled_response _ _ (source_ready X maps p sourceDatum h) ι
      tests flags covers selected taylor
  obtain ⟨bound,main,background⟩ := response_bounds X maps p sourceDatum Q O g.1 cuts
  let weak := to_source X maps p sourceDatum Q
  let out : FlagPacketResponse A seed := {
    family := O.family.weaken weak rfl
    evaluation := fun q => evaluate X maps p sourceDatum Q (O.evaluation q)
    bounds := bound
    same_inputs := O.same_inputs
    domain_subset := fun a s k _ hz => O.domain_subset a s k
      ((O.family.test a).weaken_domain_subset weak hz)
    side_weight := O.side_weight
    side_power := O.side_power
    epsilon := O.epsilon
    contours := fun a s k u hu hv => O.contours a s k u
      (by rw [(O.family.test a).geometry.common_start]; exact
        ((O.family.test a).commonStart_le_weakenCut weak).trans_lt hu) hv
    side_defining := fun a s k z hz => O.side_defining a s k z
      ((O.family.test a).weaken_domain_subset weak hz)
    cutoff_overlap := fun q c w z hz hv => O.cutoff_overlap q c w z hz hv
    threshold := O.threshold
    threshold_expressions := O.threshold_expressions
    seed_coverage := fun q z time =>
      coverAt_preparedOverlayEvaluation (mapping X maps p).coverage (prepared X maps p sourceDatum Q)
        (O.evaluation q) (O.seed_coverage q z time)
    retained_threshold_expressions := O.retained_threshold_expressions
    family_threshold_expressions := O.family_threshold_expressions
    family_ready := O.family_ready
    family_logarithm := fun a s k z hz => O.family_logarithm a s k z
      ((O.family.test a).weaken_domain_subset weak hz)
    full_forward_ray := fun a u hu ready s =>
      (O.family.test a).mem_weaken_domain_of_backstep weak rfl (O.full_forward_ray a u hu ready s)
    lifts := fun q s j =>
      (congrFun (congrFun ((mapping X maps p).evaluateOverlay_lift (prepared X maps p sourceDatum Q)
        (O.evaluation q)) s) j).trans (O.lifts q s j) }
  have kept : (rooms X maps p sourceDatum reads).familyRoom Q ι out.family := by
    change sourceDatum.path.rooms.familyRoom (demand X maps p sourceDatum Q) ι
      (O.family.weaken (PacketRequest.refines_refl _) rfl)
    rw [sameCut_family]
    exact inRoom
  have taylorOut : Nonempty (OrdinaryTaylorControl out.family (plan X maps p sourceDatum Q).working.taylorOrder) := by
    change Nonempty (OrdinaryTaylorControl (O.family.weaken (PacketRequest.refines_refl _) rfl)
      (sourcePlan X maps p sourceDatum Q).working.taylorOrder)
    rw [sameCut_family]
    exact jets
  have joins : out.KeepsJoins := by
    unfold FlagPacketResponse.KeepsJoins
    change (∀ i j, ((O.family.weaken (PacketRequest.refines_refl _) rfl).test i).geometry.epsilon j = _) ∧
      ∀ i sign j u, (((O.family.weaken (PacketRequest.refines_refl _) rfl).test i).geometry.room sign j).start < u →
        _ → (((O.family.weaken (PacketRequest.refines_refl _) rfl).test i).geometry.room sign j).good u = _
    rw [sameCut_family]
    exact g.2
  exact ⟨out,⟨O.family,O.evaluation,accepted,rfl,HEq.rfl⟩,kept,taylorOut,ordinary,anchors,
    ⟨main,background⟩,response_growth X maps p sourceDatum reads Q O g.1,joins⟩

end SourceResponse

section SourcePaths

open Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial (mapping)

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceDemand Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} (X : PacketTuple C s)
  (maps : ∀ i, LooseEvaluationMap C (X.core i)) (p : PacketPolynomial s) (sourceDatum : SourceDatum C)
  (reads : ∀ i, PreparationReadsWords (maps i).prepare)
  {Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b (sourceDatum.data.plan Q).working ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}
  {items : List (PacketAtom C)} {points : ι → ℂ} {cost : ComplexPathLiftControl}
  (L : ComplexPacketLiftFamily (D := sourceDatum.data) (R := Q) A E items points cost)

abbrev pay := polyDemand X maps p sourceDatum.data

/-- Keep the demand used for this state and the actual history
of the source continuation. Later finite requests are prepared
directly on that history. Source: `03-separation.tex:91–112,1211–1218`,
`04-calculus.tex:223–241,288–313`. -/
def paths :=
  {z : PacketRequest m n k b × L.supply.History //
     ((mapping X maps p).prepare (pay X maps p sourceDatum z.1)).Refines (L.supply.state z.2).request ∧
     (L.supply.state z.2).request.retainedJoins = z.1.retainedJoins ∧ ListsFixedZeros C z.1}

variable (z : paths X maps p sourceDatum L)

def work := (pay X maps p sourceDatum z.val.1).overlay (L.supply.state z.val.2).request

def state (held : LiftedPrefix L) : PacketPathState (polyOrdinaryTerminalCore X p) := by
  let old := L.supply.state z.val.2
  let M := mapping X maps p
  let S := pay X maps p sourceDatum z.val.1
  let K := sourceDatum.data.uniform_forward_anchors.growthBound (M.prepare z.val.1)
  have fine := z.property.1
  have enough := held.growth z.val.2 _ fine
  have shape : S.SameGrowthShape z.val.1 := ⟨rfl,rfl,rfl,rfl⟩
  have same := sourceDatum.data.uniform_forward_anchors.growthBound_sameShape _ _
    (M.growthControlInvariant _ _ shape).2
  rw [same] at enough
  have side : M.sideNeed S K ≤ S.minimumSideWeight := by
    change M.sideNeed (z.val.1.raiseSideWeight _) K ≤ max _ (M.sideNeed z.val.1 K)
    rw [M.sideNeed_raiseSideWeight]
    exact le_max_right _ _
  exact {
    request := work X maps p sourceDatum L z
    family := old.family.weaken (PacketRequest.overlay_refines_right ((M.refines S).trans fine)) rfl
    evaluation := fun q => M.evaluateOverlay fine (old.evaluation q)
    bounds := (M.boundsOfBase Unit S _ fine old.family old.evaluation K old.bounds enough side).choose }

abbrev advance (R : PacketRequest m n k b) :=
  polyNextRequest (A := X) (evalMap := maps) (p := p) (D := sourceDatum.data)
    (L.supply.state z.val.2).request R

theorem later (R : PacketRequest m n k b) (ext : LaterRequestExtension (work X maps p sourceDatum L z) R) :
    LaterRequestExtension (L.supply.state z.val.2).request (advance X maps p sourceDatum L z R) := by
  let old := (L.supply.state z.val.2).request
  let S := pay X maps p sourceDatum z.val.1
  have h := LaterRequestExtension.of_controlsLoose (PacketRequest.overlay_controls S old)
    ((polyOrdinaryEvaluationMap (polySourceTuple X maps) p).controlsLoose R)
    ext (((mapping X maps p).prepare_transitions R S).keeps (P := work X maps p sourceDatum L z) (P' := R)
      ext.2.2.2.2.2.2 Finset.Subset.rfl z.property.1.2.2.2.2.2.2.1)
  exact ⟨h.1.trans (PacketRequest.growthExtension_raiseSideWeight _ _).refines,h.2⟩

include reads in
/-- The selected source history pays the words, items and entering prefixes of
the next demand. Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313. -/
theorem advanceHeld (R : PacketRequest m n k b) (kept : HeldDemandsKept (work X maps p sourceDatum L z) R) :
    HeldDemandsKept (L.supply.state z.val.2).request (advance X maps p sourceDatum L z R) :=
  polyNextRequest_held reads z.property.1 z.property.2.2 kept

include reads in
def nextPath (R : PacketRequest m n k b) (ext : LaterRequestExtension (work X maps p sourceDatum L z) R)
    (kept : HeldDemandsKept (work X maps p sourceDatum L z) R) :
    paths X maps p sourceDatum L := by
  let step := later X maps p sourceDatum L z R ext
  let nativeHeld := advanceHeld X maps p sourceDatum reads L z R kept
  let old := (L.supply.state z.val.2).request
  have prep := polyDemandPrep_growthExtension_next (A := X) (evalMap := maps)
    (p := p) (D := sourceDatum.data) old R
  exact ⟨(R,L.supply.next z.val.2 _ step nativeHeld),
    prep.refines.trans (L.supply.requested z.val.2 _ step nativeHeld),
    (L.supply.extension_joins z.val.2 _ step nativeHeld).trans
      ((laterWordRequestJoin_retainedJoins old _).trans
        ((polyOrdinaryEvaluationMap (polySourceTuple X maps)
          p).controlsLoose R).retainedJoins),
    ListsFixedZeros.mono (R := work X maps p sourceDatum L z) ⟨z.property.2.2.1, z.property.2.2.2⟩ ext.1⟩

end SourcePaths

section SourceSupply

open Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial (mapping)

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceDemand Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} (X : PacketTuple C s)
  (maps : ∀ i, LooseEvaluationMap C (X.core i)) (p : PacketPolynomial s) (sourceDatum : SourceDatum C)
  (reads : ∀ i, PreparationReadsWords (maps i).prepare)
  {Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b (sourceDatum.data.plan Q).working ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}
  {items : List (PacketAtom C)} {points : ι → ℂ} {cost : ComplexPathLiftControl}
  (L : ComplexPacketLiftFamily (D := sourceDatum.data) (R := Q) A E items points cost)
  (held : LiftedPrefix L)

/-- Lift the exact source state at the prescribed request,
including the cap restrictions in the selected control demand.
Source: `04-calculus.tex:46–77,223–241,288–313`. -/
def initial (R : PacketRequest m n k b) (history : L.supply.History)
    (req : (L.supply.state history).request = (sourcePlan X maps p sourceDatum R).working) :
    paths X maps p sourceDatum L := by
  let src := polyDemandCapture X p sourceDatum.data R
  refine ⟨(src,history),?_,?_,listsFixedZeros_polyControlWorking X p _ (withUniformCaps R 1 zero_lt_one)⟩
  · change ((mapping X maps p).prepare (raised X maps p sourceDatum R)).Refines (L.supply.state history).request
    rw [req]
    exact prepared X maps p sourceDatum R
  · change (L.supply.state history).request.retainedJoins = src.retainedJoins
    rw [req]
    exact (sourceDatum.data.availability.initial_joins _).trans (input_controls X maps p sourceDatum R).1

theorem initial_spec (R : PacketRequest m n k b) (history : L.supply.History)
    (req : (L.supply.state history).request = (sourcePlan X maps p sourceDatum R).working)
    (t : PacketTest F n b (sourcePlan X maps p sourceDatum R).working)
    (test : HEq ((L.supply.state history).family.test ()) t) :
    let x := state X maps p sourceDatum L (initial X maps p sourceDatum L R history req) held
    x.request = (plan X maps p sourceDatum R).working ∧
    HEq (x.family.test ()) (t.weaken (to_source X maps p sourceDatum R)) ∧
    (x.evaluation ()).lift = ((L.supply.state history).evaluation ()).lift := by
  let z := initial X maps p sourceDatum L R history req
  have eq : work X maps p sourceDatum L z = (plan X maps p sourceDatum R).working := by
    change (raised X maps p sourceDatum R).overlay (L.supply.state history).request = _
    rw [req]
    rfl
  exact ⟨eq,PacketTest.weaken_heq req eq test
    (PacketRequest.overlay_refines_right (((mapping X maps p).refines _).trans z.property.1)) _,
    (mapping X maps p).evaluateOverlay_lift z.property.1 ((L.supply.state history).evaluation ())⟩

/-- All future demands are met on the chosen original paths.
For new real anchors use this same supply's independent tests
with exactly the old preparations.
Source: `03-separation.tex:91–112,1211–1218`,
`04-calculus.tex:223–241,288–313`. -/
def supply : PacketPathSupply (polyOrdinaryTerminalCore X p) (datum X maps p sourceDatum reads) where
  History := paths X maps p sourceDatum L
  state z := state X maps p sourceDatum L z held
  free_rules z := L.supply.free_rules z.val.2
  next := nextPath X maps p sourceDatum reads L
  requested z R ext kept := PacketRequest.overlay_refines_left (polyDemand_refines R)
    (((mapping X maps p).refines _).trans (nextPath X maps p sourceDatum reads L z R ext kept).property.1)
  compatible z R ext kept := LaterRequestExtension.overlay_step ext
    (L.supply.compatible z.val.2 _ (later X maps p sourceDatum L z R ext) (advanceHeld X maps p sourceDatum reads L z R kept))
    (polyDemand_refines R) (fun _ ht _ => ht)
  initial_joins := (datum X maps p sourceDatum reads).availability.initial_joins
  extension_joins z R ext kept := (nextPath X maps p sourceDatum reads L z R ext kept).property.2.1
  clock_expression z := L.supply.clock_expression z.val.2
  gap_expressions z := L.supply.gap_expressions z.val.2
  same_path z R ext kept := L.supply.same_path z.val.2 _ (later X maps p sourceDatum L z R ext) (advanceHeld X maps p sourceDatum reads L z R kept)
  anchor z R ext kept := L.supply.anchor z.val.2 _ (later X maps p sourceDatum L z R ext) (advanceHeld X maps p sourceDatum reads L z R kept)
  lifts z R ext kept := by
    have liftEq (path : paths X maps p sourceDatum L) :
        ((state X maps p sourceDatum L path held).evaluation ()).lift = ((L.supply.state path.val.2).evaluation ()).lift :=
      (mapping X maps p).evaluateOverlay_lift path.property.1 ((L.supply.state path.val.2).evaluation ())
    exact (liftEq (nextPath X maps p sourceDatum reads L z R ext kept)).trans
      ((L.supply.lifts z.val.2 _ (later X maps p sourceDatum L z R ext) (advanceHeld X maps p sourceDatum reads L z R kept)).trans (liftEq z).symm)
  joins z R ext kept s j hj := by
    have room (path : paths X maps p sourceDatum L) :
        ((state X maps p sourceDatum L path held).family.test ()).geometry.room s j =
          ((L.supply.state path.val.2).family.test ()).geometry.room s j :=
      ((L.supply.state path.val.2).family.test ()).weaken_room_of_backstep
        (PacketRequest.refines_refl _) rfl s j
    simp only [room]
    exact L.supply.joins z.val.2 _ (later X maps p sourceDatum L z R ext) (advanceHeld X maps p sourceDatum reads L z R kept) s j hj
  join_collars z R ext kept s j hj := by
    have room (path : paths X maps p sourceDatum L) :
        ((state X maps p sourceDatum L path held).family.test ()).geometry.room s j =
          ((L.supply.state path.val.2).family.test ()).geometry.room s j :=
      ((L.supply.state path.val.2).family.test ()).weaken_room_of_backstep
        (PacketRequest.refines_refl _) rfl s j
    simp only [room]
    exact L.supply.join_collars z.val.2 _ (later X maps p sourceDatum L z R ext) (advanceHeld X maps p sourceDatum reads L z R kept) s j hj
  collar_window z R ext kept :=
    (((polyOrdinaryEvaluationMap (polySourceTuple X maps) p).controlsLoose
      R).collarWindowConstant).symm.le.trans
        (L.supply.collar_window z.val.2 _ (later X maps p sourceDatum L z R ext) (advanceHeld X maps p sourceDatum reads L z R kept))
  through_anchors R targets := by
    let P := (polyOrdinaryCentralOperation X p).restriction
    let M := mapping X maps p
    let S := raised X maps p sourceDatum R
    let h := prepared X maps p sourceDatum R
    obtain ⟨tests,history,realizes⟩ := L.supply.through_anchors (demand X maps p sourceDatum R)
      (targets.ofRestrictionSmaller P (show (plan X maps p sourceDatum R).working.ordinary.smaller ⊆
        (sourcePlan X maps p sourceDatum R).working.ordinary.smaller from Set.Subset.rfl))
    refine ⟨IndependentAnchorTests.ofOverlayLooseMap (S := S) P M h tests M.coverage,
      fun a => initial X maps p sourceDatum L R (history a) (realizes a).1,fun a => ?_⟩
    obtain ⟨eq,same,agree⟩ := initial_spec X maps p sourceDatum L held R (history a) (realizes a).1
      (tests.family.test a) (realizes a).2.1
    exact ⟨eq,same,agree.trans ((realizes a).2.2.trans
      (M.evaluateOverlay_lift h (tests.evaluation a)).symm)⟩

theorem supply_growth :
    AvailabilityLabelGrowth (supply X maps p sourceDatum reads L held) (datum X maps p sourceDatum reads).uniform_forward_anchors.growthBound := by
  intro z R le
  change paths X maps p sourceDatum L at z
  let old := L.supply.state z.val.2
  exact polynomialForward_labelGrowth X maps p sourceDatum.data
    z.property.1 old.family old.evaluation (held.growth z.val.2) R le

end SourceSupply

section SourceAtoms

open Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial (mapping)

open Hilbert16.CleanRoom Hilbert16.CleanRoom.Calculation

open Filter Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.LocalElimination Hilbert16.PacketCalculus.SourceDemand
open Hilbert16.InversePackets.DatumEstimates
open scoped Topology

open private sameCut_test from
  Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} (X : PacketTuple C s)
  (maps : ∀ i, LooseEvaluationMap C (X.core i)) (p : PacketPolynomial s) (sourceDatum : SourceDatum C)
  (reads : ∀ i, PreparationReadsWords (maps i).prepare)

/-- The nonterminal operand reads needed at one polynomial label.
Only the owning band enters this comparison. The target uses the
captured evaluation at the returned chart sample.
Source: `04-calculus.tex:95–109,223–241,245–313`. -/
structure RawSampleTransport where
  reads : Bool → (j : Fin m) → Space j.val → List (PacketAtom C)
  occurs : ∀ {R : PacketRequest m n k b} (t : PacketTest F n b R)
    (side : Bool) (j : Fin m) (α : Space j.val) (z : ℂ),
    t.RawSampleOccurrence side j.castSucc z → ∀ a ∈ reads side j α, a.OccursAt t z
  paid : ∀ (Q : PacketRequest m n k b) (t : PacketTest F n b (sourcePlan X maps p sourceDatum Q).working)
    (E : PacketEvaluation C t) (side : Bool) (j : Fin m) (α : Space j.val) (z : ℂ),
    z ∈ (evaluate X maps p sourceDatum Q E).domain side ⟨j.castSucc, α⟩ →
    ∀ a ∈ reads side j α, z ∈ a.domain E
  matchRaw : ∀ (R Q : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (sourcePlan X maps p sourceDatum Q).working ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (items : List (PacketAtom C)) (points : ι → ℂ) (cost : ComplexPathLiftControl)
    (L : ComplexPacketLiftFamily (D := sourceDatum.data) (R := demand X maps p sourceDatum Q) A E items points cost)
    (_held : LiftedPrefix L)
    (q : ι) (side : Bool) (j : Fin m) (α : Space j.val),
    points q ∈ (evaluate X maps p sourceDatum Q (E q)).domain side ⟨j.castSucc, α⟩ →
    (∀ a ∈ reads side j α, a ∈ items) →
    ∀ (req : L.request = demand X maps p sourceDatum R),
    let t : PacketTest F n b (sourcePlan X maps p sourceDatum R).working :=
      congrArg (fun U => (sourceDatum.data.plan U).working) req ▸ L.family.test q
    ∃ Z : PacketEvaluation C t, HEq (L.evaluation q) Z ∧
      let a : PacketAtom (polyOrdinaryTerminalCore X p) := .raw side ⟨j.castSucc, α⟩
      points q ∈ a.domain (evaluate X maps p sourceDatum R Z) ∧
      ∀ (v : RepresentativeAt a.function (a.evaluation (evaluate X maps p sourceDatum Q (E q))).lift
            ((A.test q).input (points q)))
        (w : RepresentativeAt a.function (a.evaluation (evaluate X maps p sourceDatum R Z)).lift
            (t.input (points q))),
        a.function.value v.representative =ᶠ[𝓝 ((A.test q).input (points q))]
          a.function.value w.representative

variable (rawReads : RawSampleTransport X maps p sourceDatum)

/-- Terminal coefficients have their ordinary representative on any mark. -/
theorem terminal_raw_transfer (side : Bool) (ν : Space m)
    (x : ComplexSpace (n+k)) (u v : T) :
    Transfers ((polyOrdinaryTerminalCore X p).raw side (PacketLabel.leaf m ν)) x u v := by
  change Transfers (polyOrdinaryTerminalRaw X p side (PacketLabel.leaf m ν)) x u v
  rw [polyOrdinaryTerminalRaw_leaf]
  intro old
  exact ⟨⟨v,old.contains,rfl⟩,EventuallyEq.rfl⟩

def atoms : PacketAtom (polyOrdinaryTerminalCore X p) → List (PacketAtom C)
  | .raw side ⟨depth, label⟩ =>
      Fin.lastCases (motive := fun depth => Space depth.val → List (PacketAtom C))
        (fun _ => []) (rawReads.reads side) depth label
  | .backgroundRaw j s a => [.backgroundRaw j s a]
  | .logarithm s j l => [.logarithm s j l]
  | .background s j l => [.background s j l]
  | .cutoff c => [.cutoff c]

variable {Q R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b (sourcePlan X maps p sourceDatum Q).working ι}
  {E : ∀ q, PacketEvaluation C (A.test q)}
  {items : List (PacketAtom C)} {points : ι → ℂ} {cost : ComplexPathLiftControl}

theorem paid_atoms {t : PacketTest F n b (sourcePlan X maps p sourceDatum Q).working}
    (Z : PacketEvaluation C t) (u : PacketAtom (polyOrdinaryTerminalCore X p)) {z : ℂ}
    (old : z ∈ u.domain (evaluate X maps p sourceDatum Q Z)) :
    ∀ c ∈ atoms X maps p sourceDatum rawReads u, z ∈ c.domain Z := by
  intro c hc
  cases u with
  | raw s a =>
    obtain ⟨d,v⟩ := a
    induction d using Fin.lastCases with
    | last => simp [atoms] at hc
    | cast j =>
      apply rawReads.paid Q t Z s j v z old c
      simpa [atoms] using hc
  | backgroundRaw j s a =>
    obtain rfl : c = .backgroundRaw j s a := List.mem_singleton.mp hc
    exact old
  | background s j l =>
    obtain rfl : c = .background s j l := List.mem_singleton.mp hc
    exact t.weaken_domain_subset (to_source X maps p sourceDatum Q) (sign := s) (j := j) old
  | logarithm s j l =>
    obtain rfl : c = .logarithm s j l := List.mem_singleton.mp hc
    exact t.weaken_domain_subset (to_source X maps p sourceDatum Q) (sign := s) (j := j) old
  | cutoff v =>
    obtain rfl : c = .cutoff v := List.mem_singleton.mp hc
    exact old

/-- Each prefix needed by a nonterminal raw retains its signed occurrence.
Source: `04-calculus.tex:95–109,128–133,147–153,245–264`. -/
theorem occurs_atoms {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (u : PacketAtom (polyOrdinaryTerminalCore X p)) {z : ℂ}
    (occurrence : u.OccursAt t z) : ∀ c ∈ atoms X maps p sourceDatum rawReads u, c.OccursAt t z := by
  intro c hc
  cases u with
  | raw side a =>
    obtain ⟨d,v⟩ := a
    induction d using Fin.lastCases with
    | last => simp [atoms] at hc
    | cast j =>
      apply rawReads.occurs t side j v z occurrence c
      simpa [atoms] using hc
  | backgroundRaw l side a =>
    obtain rfl : c = .backgroundRaw l side a := List.mem_singleton.mp hc
    exact occurrence
  | background side j l =>
    obtain rfl : c = .background side j l := List.mem_singleton.mp hc
    exact occurrence
  | logarithm side j l =>
    obtain rfl : c = .logarithm side j l := List.mem_singleton.mp hc
    exact occurrence
  | cutoff v =>
    obtain rfl : c = .cutoff v := List.mem_singleton.mp hc
    exact occurrence

/-- The nonterminal and ordinary coefficients remain on their
owning rooms. The other atom comparisons are those of the one
source continuation returned for this finite request.
Source: `04-calculus.tex:95–109,223–241,245–264,692–705`. -/
theorem matched (L : ComplexPacketLiftFamily (D := sourceDatum.data) (R := demand X maps p sourceDatum Q)
    A E items points cost) (held : LiftedPrefix L) (q : ι)
    (u : PacketAtom (polyOrdinaryTerminalCore X p)) (old : points q ∈ u.domain (evaluate X maps p sourceDatum Q (E q)))
    (listed : ∀ a ∈ atoms X maps p sourceDatum rawReads u, a ∈ items) (req : L.request = demand X maps p sourceDatum R) :
    let t : PacketTest F n b (sourcePlan X maps p sourceDatum R).working :=
      congrArg (fun X => (sourceDatum.data.plan X).working) req ▸ L.family.test q
    ∃ Z : PacketEvaluation C t, HEq (L.evaluation q) Z ∧
      points q ∈ u.domain (evaluate X maps p sourceDatum R Z) ∧
      ∀ (v : RepresentativeAt u.function (u.evaluation (evaluate X maps p sourceDatum Q (E q))).lift
            ((A.test q).input (points q)))
        (w : RepresentativeAt u.function (u.evaluation (evaluate X maps p sourceDatum R Z)).lift
            (t.input (points q))),
        u.function.value v.representative =ᶠ[𝓝 ((A.test q).input (points q))]
          u.function.value w.representative := by
  cases u
  case raw s a =>
    obtain ⟨d,v⟩ := a
    induction d using Fin.lastCases with
    | cast j =>
      apply rawReads.matchRaw R Q ι A E items points cost L held q s j v old _ req
      simpa [atoms] using listed
    | last =>
      have move := Exponential.label_target L q held
      cases L with
      | mk target family output cov ord service history ask test marks freeLog
          jets input start ready bound small geometry poly buffer domains germs =>
        change target = demand X maps p sourceDatum R at req
        subst target
        refine ⟨output q,HEq.rfl,?_⟩
        have here : points q ∈ polyLabelRoom (A.test q) s (PacketLabel.leaf m v) := by
          have room : points q ∈ polyLabelRoom
              ((A.test q).weaken (PacketRequest.refines_refl _)) s (PacketLabel.leaf m v) := old.1.1.2
          rwa [sameCut_test] at room
        obtain ⟨there,j,inside⟩ := move s (PacketLabel.leaf m v) here
        have targetRoom : points q ∈ polyLabelRoom
            ((family.test q).weaken (PacketRequest.refines_refl _)) s (PacketLabel.leaf m v) := by
          rw [sameCut_test]
          exact there
        let targetMark := ((evaluate X maps p sourceDatum R (output q)).raw s (PacketLabel.leaf m v)).lift
        obtain ⟨u,_⟩ := ((evaluate X maps p sourceDatum Q (E q)).raw s (PacketLabel.leaf m v)).sample_representative old
        obtain ⟨w,eq⟩ := terminal_raw_transfer X p s v _ _ targetMark u
        refine ⟨⟨⟨⟨⟨((family.test q).room_ordinary_range inside).1,
          (family.test q).geometry.path_domain s j inside⟩,targetRoom⟩,
          ⟨w.representative,(input q).symm ▸ w.contains,w.same_lift⟩⟩, ?_⟩,?_⟩
        · simp [polyOperandRegion]
        · intro a' b'
          exact (a'.same_germ u).trans (eq.trans
            (w.same_germ ⟨b'.representative,input q ▸ b'.contains,b'.same_lift⟩))
  all_goals
    cases L with
    | mk target family output cov ord service history ask test marks freeLog
        jets input start ready bound small geometry poly buffer domains germs =>
      change target = demand X maps p sourceDatum R at req
      subst target
      refine ⟨output q,HEq.rfl,?_⟩
      have ha := listed _ List.mem_cons_self
      refine ⟨?_,germs q _ ha⟩
      first
      | exact domains q _ ha
      | exact (family.test q).mem_weaken_domain_of_backstep (to_source X maps p sourceDatum R) rfl
          (domains q _ ha)

end SourceAtoms

section SourceContinuation

open Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial (mapping)

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.PacketCalculus Hilbert16.PacketCalculus.SourceDemand Hilbert16.InversePackets.DatumEstimates
open scoped Topology

open private sameCut_family from
  Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} (X : PacketTuple C s)
  (maps : ∀ i, LooseEvaluationMap C (X.core i)) (p : PacketPolynomial s) (sourceDatum : SourceDatum C)
  (reads : ∀ i, PreparationReadsWords (maps i).prepare)
  (rawReads : RawSampleTransport X maps p sourceDatum)

/-- The captured polynomial keeps the tested base backgrounds,
cutoffs and free inputs. Its lifted family and later histories
come from the same source continuation.
Source: `03-separation.tex:91–112,1211–1218`,
`04-calculus.tex:95–109,185–196,223–241,245–313`. -/
def continuation : RoomComplexPathSupply (polyOrdinaryTerminalCore X p) (datum X maps p sourceDatum reads) where
  rooms := rooms X maps p sourceDatum reads
  evaluations := admission X maps p sourceDatum reads
  ready := ready X maps p sourceDatum
  ready_exists := ready_exists X maps p sourceDatum
  ready_enlarge _ _ _ h le join buffer safe collar :=
    ⟨h.1.trans le,sourceDatum.path.ready_enlarge _ _ _ h.2 le join buffer safe collar⟩
  refines _ _ h := (ready_plan X maps p sourceDatum reads h).1
  retained_joins _ _ h := (ready_plan X maps p sourceDatum reads h).2.1
  buffer_requests _ _ h := (ready_plan X maps p sourceDatum reads h).2.2.1
  safe_interval _ _ h := (ready_plan X maps p sourceDatum reads h).2.2.2.1
  collar_window _ _ h := (ready_plan X maps p sourceDatum reads h).2.2.2.2.1
  order _ _ h := (ready_plan X maps p sourceDatum reads h).2.2.2.2.2.1
  planned _ _ h := (ready_plan X maps p sourceDatum reads h).2.2.2.2.2.2
  controlled_response := controlled X maps p sourceDatum reads
  lifts := by
    intro R Q h ι A E accepted covers selected jets terms order μ
    obtain ⟨original,evaluation,admitted,eq,agree⟩ := accepted
    subst A
    have same := eq_of_heq agree
    subst E
    let before := to_source X maps p sourceDatum Q
    have oldRooms : sourceDatum.path.rooms.familyRoom (demand X maps p sourceDatum Q) ι original := by
      change sourceDatum.path.rooms.familyRoom (demand X maps p sourceDatum Q) ι
        (original.weaken (PacketRequest.refines_refl _) rfl) at selected
      rwa [sameCut_family] at selected
    change OrdinaryTaylorControl (original.weaken (PacketRequest.refines_refl _) rfl)
      (sourcePlan X maps p sourceDatum Q).working.taylorOrder at jets
    rw [sameCut_family] at jets
    let items := terms.flatMap (atoms X maps p sourceDatum rawReads)
    obtain ⟨cost,H,far,lift⟩ := sourceDatum.path.lifts _ _
      (source_ready X maps p sourceDatum h) ι original evaluation admitted covers oldRooms jets items order μ
    refine ⟨cost,H,far,?_⟩
    intro points anchor sampled enough dom samples occurrences nonreal incident ordinary
    have needed (q : ι) (a : PacketAtom C) (ha : a ∈ items) :
        points q ∈ a.domain (evaluation q) := by
      obtain ⟨u,hu,uses⟩ := List.mem_flatMap.mp ha
      exact paid_atoms X maps p sourceDatum rawReads (Q := Q) (evaluation q) u (samples q u hu) a uses
    have used (q : ι) (a : PacketAtom C) (ha : a ∈ items) :
        a.OccursAt (original.test q) (points q) := by
      obtain ⟨u, hu, reads⟩ := List.mem_flatMap.mp ha
      have occurrence := occurrences q u hu
      have originalOccurrence : u.OccursAt (original.test q) (points q) := by
        cases u <;> first | exact PacketTest.RawSampleOccurrence.of_weaken before occurrence | trivial
      exact occurs_atoms X maps p sourceDatum rawReads u originalOccurrence a reads
    have oldBands (q : ι) : ∃ s j, points q ∈ ((original.test q).geometry.room s j).domain := by
      obtain ⟨s,j,hz⟩ := incident q
      exact ⟨s,j,(original.test q).weaken_domain_subset before hz⟩
    obtain ⟨L,req,inRoom,ok,held,zero,constraints⟩ :=
      lift points anchor sampled enough dom needed used nonreal oldBands ordinary
    cases L with
    | mk target family output cov ord service history ask test marks freeLog
        matchedJets input start atPoint bound small geometry poly buffer domains germs =>
      change target = demand X maps p sourceDatum R at req
      subst target
      let V : ComplexPacketLiftFamily (D := sourceDatum.data) (R := demand X maps p sourceDatum Q)
          original evaluation items points cost :=
        ⟨_,family,output,cov,ord,service,history,ask,test,marks,freeLog,matchedJets,
          input,start,atPoint,bound,small,geometry,poly,buffer,domains,germs⟩
      let B := family.weaken (to_source X maps p sourceDatum R) rfl
      let out := fun q => evaluate X maps p sourceDatum R (output q)
      let old := fun q => evaluate X maps p sourceDatum Q (evaluation q)
      let path := fun q => initial X maps p sourceDatum V R (history q) (ask q)
      have actual (q : ι) := initial_spec X maps p sourceDatum V held R (history q) (ask q)
        (family.test q) (test q)
      have preserved (q : ι) (u : PacketAtom (polyOrdinaryTerminalCore X p)) (hu : u ∈ terms) :
          points q ∈ u.domain (out q) ∧
          ∀ (v : RepresentativeAt u.function (u.evaluation (old q)).lift
                ((original.test q).input (points q)))
            (w : RepresentativeAt u.function (u.evaluation (out q)).lift
                ((B.test q).input (points q))),
            u.function.value v.representative =ᶠ[𝓝 ((original.test q).input (points q))]
              u.function.value w.representative := by
        obtain ⟨Z,hz,rest⟩ := matched X maps p sourceDatum rawReads (R := R) (Q := Q) V held q u (samples q u hu)
          (fun a ha => List.mem_flatMap.mpr ⟨u,hu,ha⟩) rfl
        have ez : output q = Z := eq_of_heq hz
        subst Z
        exact rest
      let result : ComplexPacketLiftFamily (D := datum X maps p sourceDatum reads) (R := Q)
          (original.weaken (to_source X maps p sourceDatum Q) rfl) old terms points cost :=
        ⟨R,B,out,cov,ord,supply X maps p sourceDatum reads V held,path,fun q => (actual q).1,
          fun q => (actual q).2.1,fun q => (actual q).2.2.trans ((marks q).trans
            ((mapping X maps p).evaluateOverlay_lift (prepared X maps p sourceDatum R) (output q)).symm),
          freeLog,matchedJets,input,start,atPoint,bound,small,geometry,poly,buffer,
          fun q u hu => (preserved q u hu).1,fun q u hu => (preserved q u hu).2⟩
      have kept : (rooms X maps p sourceDatum reads).familyRoom R ι B := by
        change sourceDatum.path.rooms.familyRoom (demand X maps p sourceDatum R) ι
          (family.weaken (PacketRequest.refines_refl _) rfl)
        rw [sameCut_family]
        exact inRoom
      exact ⟨result,rfl,kept,⟨family,output,ok,rfl,HEq.rfl⟩,
        ⟨supply_growth X maps p sourceDatum reads V held, fun q s k hz =>
          (family.test q).mem_weaken_domain_of_backstep (to_source X maps p sourceDatum R) rfl
            (held.bands q s k ((original.test q).weaken_domain_subset before hz))⟩,zero,constraints⟩

end SourceContinuation

section SourceMapLaw

open Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial (mapping)

open Filter Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
  Hilbert16.PacketCalculus.SourceDemand Hilbert16.CleanRoom
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} (X : PacketTuple C s)
  (maps : ∀ i, LooseEvaluationMap C (X.core i)) (p : PacketPolynomial s) (sourceDatum : SourceDatum C)
  (reads : ∀ i, PreparationReadsWords (maps i).prepare)

/-- A read of a nonterminal raw function lies in the room of its band.
Source: `04-calculus.tex:95–109,223–241`. -/
theorem raw_owning_room {R : PacketRequest m n k b}
    {t : PacketTest F n b (sourcePlan X maps p sourceDatum R).working} (E : PacketEvaluation C t)
    {z : ℂ} {side : Bool} {j : Fin m} {α : Space j.val}
    (old : z ∈ (evaluate X maps p sourceDatum R E).domain side ⟨j.castSucc,α⟩) :
    z ∈ (t.geometry.room side j).domain := by
  have inside : z ∈ polyLabelRoom (t.weaken (to_source X maps p sourceDatum R)) side ⟨j.castSucc,α⟩ :=
    old.1.1.2
  rw [polyLabelRoom_band,t.weaken_room_of_backstep (to_source X maps p sourceDatum R) rfl side j] at inside
  exact inside

/-- The captured source lift provides representatives, germs and the same
owning rooms for the local map's finite list of atoms.
Source: `04-calculus.tex:95–109,223–241,245–313`. -/
def RawSampleTransport.ofMap (M : MapSampleTransport (mapping X maps p)) :
    RawSampleTransport X maps p sourceDatum where
  reads side j a := M.reads (.raw side ⟨j.castSucc,a⟩)
  occurs t side j a z occurrence := M.occurs t (.raw side ⟨j.castSucc,a⟩) z occurrence
  paid Q t E side j a z old :=
    M.paid (prepared X maps p sourceDatum Q) E (.raw side ⟨j.castSucc,a⟩) z old
  matchRaw := by
    intro R Q ι A E items points cost L held q side j a old listed req
    cases L with
    | mk target family output cov order path history ask test marks freeLog
        jets input start ready bound small geometry poly buffer domains germs =>
      change target = demand X maps p sourceDatum R at req
      subst target
      refine ⟨output q,HEq.rfl,?_⟩
      let raw : PacketAtom (polyOrdinaryTerminalCore X p) := .raw side ⟨j.castSucc,a⟩
      have inside := raw_owning_room X maps p sourceDatum (E q) old
      have rooms := held.bands q
      have ordinary := ((family.test q).room_ordinary_range (rooms side j inside)).1
      have paired (c) (hc : c ∈ M.reads raw) : AtomSample (E q) (output q) (points q) c := by
        have ha := listed c hc
        obtain ⟨t,_⟩ := (c.evaluation (output q)).sample_representative (domains q c ha)
        refine ⟨domains q c ha,fun r => ?_⟩
        exact ⟨⟨t.representative,input q ▸ t.contains,t.same_lift⟩,germs q c ha r t⟩
      obtain ⟨there,transfer⟩ := M.matchSample (prepared X maps p sourceDatum Q) (prepared X maps p sourceDatum R)
        (E q) (output q) raw (points q) (input q) ordinary rooms old paired
      refine ⟨there,?_⟩
      intro v w
      obtain ⟨q',eq⟩ := transfer v
      exact eq.trans (q'.same_germ ⟨w.representative,input q ▸ w.contains,w.same_lift⟩)

end SourceMapLaw

#print axioms continuation
end Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial.ExplicitSource
