import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GrowthTransportShape
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Inputs
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Readiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolyPlannedEstimates
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolyBounds
import Hilbert16.PacketCalculus.PolyRawInput
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.SourceDemand.CanonicalRequests
import Hilbert16.PacketCalculus.SourceDemand.CapSensitivity
import Hilbert16.PacketCalculus.SourceDemand.Pending.RestrictCapsGrowthExtension
import Hilbert16.PacketCalculus.SourceDemand.Pending.UniformCapsGrowthExtension
import Hilbert16.PacketCalculus.SourceDemand.PolynomialRequests
import Hilbert16.PacketCalculus.SourceDemand.PolynomialSeeds
/-! # Controlled responses for a captured polynomial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceDemand Hilbert16.InversePackets.DatumEstimates
open private sameCut_family from
  Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} (X : PacketTuple C s)
  (maps : ∀ i, LooseEvaluationMap C (X.core i)) (p : PacketPolynomial s) (law : ComplexDatumLaw C)
  (reads : ∀ i, PreparationReadsWords (maps i).prepare)

def rooms : SupplyRooms (polyOrdinaryTerminalCore X p) (datum X maps p law reads) :=
  polynomialDatumRooms X maps p law.choose reads law.choose_spec.1.some.rooms

def evaluate (R : PacketRequest m n k b) {t : PacketTest F n b (sourcePlan X maps p law R).working}
    (E : PacketEvaluation C t) :
    PacketEvaluation (polyOrdinaryTerminalCore X p) (t.weaken (to_source X maps p law R)) :=
  (mapping X maps p).evaluateOverlay (prepared X maps p law R) E

def admission : DatumEvaluationRooms (polyOrdinaryTerminalCore X p) (datum X maps p law reads) where
  accepts R ι A V :=
    ∃ (tests : ControlledPacketTests F b (sourcePlan X maps p law R).working ι)
      (source : ∀ q, PacketEvaluation C (tests.test q)),
      law.choose_spec.1.some.evaluations.accepts (demand X maps p law R) ι tests source ∧
      A = tests.weaken (to_source X maps p law R) rfl ∧
      HEq V (fun q => evaluate X maps p law R (source q))

section Response

variable (R : PacketRequest m n k b) {ι : Type}
  {A : ControlledPacketTests F b (sourcePlan X maps p law R).working ι}
  {seed : ∀ q, PacketFlagEvaluation C (A.test q)}
  (O : FlagPacketResponse A seed)

def HasGrowth : Prop :=
  ∀ L, L.GrowthExtension (demand X maps p law R) →
    PacketLabelGrowth O.family O.evaluation L (law.choose.uniform_forward_anchors.growthBound L)

/-- Restore the growth shape of the original request after
restricting the numerical caps at the captured source.
Source: `03-separation.tex:91–112`, `04-calculus.tex:245–313`. -/
theorem source_growth (g : HasGrowth X maps p law R O)
    {U : PacketRequest m n k b}
    (ext : U.GrowthExtension (polyBaseDemandCapture X maps
      p law.choose R)) :
    PacketLabelGrowth O.family O.evaluation U (law.choose.uniform_forward_anchors.growthBound U) := by
  let J := restrictCaps U R.maximumJoinEpsilon R.maximumJoinEpsilon_positive
  have grow := g J (restrictCaps_growthExtension ext R.maximumJoinEpsilon
    R.maximumJoinEpsilon_positive)
  rw [law.choose.uniform_forward_anchors.growthBound_sameShape J U ⟨rfl,rfl,rfl,rfl⟩] at grow
  exact PacketLabelGrowth.of_sameShape (L := U) (L' := J) ⟨rfl,rfl,rfl,rfl⟩ grow

theorem response_growth (g : HasGrowth X maps p law R O)
    (L : PacketRequest m n k b) (h : L.GrowthExtension R) :
    PacketLabelGrowth (O.family.weaken (to_source X maps p law R) rfl)
      (fun q => evaluate X maps p law R (O.evaluation q)) L
      ((datum X maps p law reads).uniform_forward_anchors.growthBound L) := by
  let U := withUniformCaps R 1 zero_lt_one
  let Y := withUniformCaps L 1 zero_lt_one
  let M := mapping X maps p
  let S := raised X maps p law R
  have ext : Y.GrowthExtension S := (withUniformCaps_growthExtension h 1 zero_lt_one).trans
    (polyRaised_growthExtension (A := X) (evalMap := maps) (p := p)
      (D := law.choose) U)
  have pay : (M.prepare Y).GrowthExtension
      (polyBaseDemandCapture X maps p law.choose R) := by
    have le := M.prepare_growthExtension Y S ext
    unfold M mapping S raised at le
    rw [polyRaisedPrep_eq] at le
    exact le
  have growth := M.growthOfBase ι S _ (prepared X maps p law R) O.family O.evaluation Y
    (law.choose.uniform_forward_anchors.growthBound (M.prepare Y)) ext
    (source_growth X maps p law R O g pay)
  have same := PacketRequest.transport_sameShape M.growthControlInvariant
    law.choose.uniform_forward_anchors.growthBound_sameShape Y L ⟨rfl,rfl,rfl,rfl⟩
  rw [same] at growth
  exact PacketLabelGrowth.of_sameShape (L := L) (L' := Y) ⟨rfl,rfl,rfl,rfl⟩ growth

/-- Both cuts come from the corresponding fixed plans. The
original response supplies all background bounds even at the
zero and constant labels. Source: `03-separation.tex:132–147`,
`04-calculus.tex:95–109,245–313`. -/
theorem response_bounds (g : HasGrowth X maps p law R O) (cuts : PlannedCuts (sourcePlan X maps p law R) O) :
    ∃ B : DifferentiatedPacketBounds (O.family.weaken (to_source X maps p law R) rfl)
      (fun q => evaluate X maps p law R (O.evaluation q)),
      (∀ t ht, (B.transition t ht).truncation = (plan X maps p law R).truncation t ht) ∧
      ∀ l s j t ht matchAt, (B.background_transition l s j t ht matchAt).truncation =
        (plan X maps p law R).backgroundTruncation l s j t ht matchAt := by
  let U := withUniformCaps R 1 zero_lt_one
  let M := mapping X maps p
  let S := raised X maps p law R
  let K := law.choose.uniform_forward_anchors.growthBound
    (polyPrep X maps p law.choose U)
  have enough : PacketLabelGrowth O.family O.evaluation (M.prepare S) K := by
    unfold M mapping S raised
    rw [polyRaisedPrep_eq]
    exact PacketLabelGrowth.raiseSideWeight
      (source_growth X maps p law R O g
        (polyPrepared_growthExtension_base X maps p law.choose U))
  have side : M.sideNeed S K ≤ S.minimumSideWeight := by
    change M.sideNeed ((polySrc X p law.choose U).raiseSideWeight
      (polyRaise X maps p law.choose U)) K ≤
      max _ (polyRaise X maps p law.choose U)
    rw [M.sideNeed_raiseSideWeight]
    exact le_max_right _ _
  let pay := prepared X maps p law R
  let data := Classical.choice (polyRawInput_exists (polySourceTuple X maps)
    p pay ι O.family O.evaluation O.bounds K enough side)
  refine ⟨polyDifferentiatedBoundsOfBase X maps p pay ι
    O.family O.evaluation O.bounds data,fun _ _ => rfl,?_⟩
  intro l s j t ht matchAt
  exact cuts.2 l s j t ((to_source X maps p law R).2.2.2.2.2.2.1 t ht) matchAt

#print axioms response_growth
#print axioms response_bounds

end Response

/-- The chart's own continuation supplies the selected family,
its ordinary tests and its retained determinations. Evaluate the
polynomial on that same family.
Source: `04-calculus.tex:46–77,95–109,223–241,245–313`. -/
theorem controlled (R Q : PacketRequest m n k b) (h : ready X maps p law R Q)
    (ι : Type) (A : ControlledPacketTests F b (plan X maps p law Q).working ι)
    (seed : ∀ q, PacketFlagEvaluation (polyOrdinaryTerminalCore X p) (A.test q))
    (covers : A.Covers (plan X maps p law Q).comparisons)
    (selected : (rooms X maps p law reads).familyRoom Q ι A)
    (taylor : OrdinaryTaylorControl A (plan X maps p law Q).working.taylorOrder) :
    ∃ B : FlagPacketResponse A seed,
      (admission X maps p law reads).accepts Q ι B.family B.evaluation ∧
      (rooms X maps p law reads).familyRoom Q ι B.family ∧
      Nonempty (OrdinaryTaylorControl B.family (plan X maps p law Q).working.taylorOrder) ∧
      (∀ j, (B.family.test j).ordinary = (A.test j).ordinary) ∧
      (∀ j, (A.test j).workingAnchor ≤ (B.family.test j).workingAnchor) ∧
      PlannedCuts (plan X maps p law Q) B ∧
      (∀ L, L.GrowthExtension Q → PacketLabelGrowth B.family B.evaluation L
        ((datum X maps p law reads).uniform_forward_anchors.growthBound L)) ∧ B.KeepsJoins := by
  let tests : ControlledPacketTests F b (sourcePlan X maps p law Q).working ι := polyTestsRetype A
  let flags := polynomialSeedToBase (A := X) (p := p) A seed
  obtain ⟨O,accepted,inRoom,jets,ordinary,anchors,cuts,g,keepsO⟩ :=
    law.choose_spec.1.some.controlled_response _ _ (source_ready X maps p law h) ι
      tests flags covers selected taylor
  obtain ⟨bound,main,background⟩ := response_bounds X maps p law Q O g cuts
  let weak := to_source X maps p law Q
  let out : FlagPacketResponse A seed := {
    family := O.family.weaken weak rfl
    evaluation := fun q => evaluate X maps p law Q (O.evaluation q)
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
      coverAt_preparedOverlayEvaluation (mapping X maps p).coverage (prepared X maps p law Q)
        (O.evaluation q) (O.seed_coverage q z time)
    retained_threshold_expressions := O.retained_threshold_expressions
    family_threshold_expressions := O.family_threshold_expressions
    family_ready := O.family_ready
    family_logarithm := fun a s k z hz => O.family_logarithm a s k z
      ((O.family.test a).weaken_domain_subset weak hz)
    full_forward_ray := fun a u hu ready s =>
      (O.family.test a).mem_weaken_domain_of_backstep weak rfl (O.full_forward_ray a u hu ready s)
    lifts := fun q s j =>
      (congrFun (congrFun ((mapping X maps p).evaluateOverlay_lift (prepared X maps p law Q)
        (O.evaluation q)) s) j).trans (O.lifts q s j) }
  have kept : (rooms X maps p law reads).familyRoom Q ι out.family := by
    change law.choose_spec.1.some.rooms.familyRoom (demand X maps p law Q) ι
      (O.family.weaken (PacketRequest.refines_refl _) rfl)
    rw [sameCut_family]
    exact inRoom
  have taylorOut : Nonempty (OrdinaryTaylorControl out.family (plan X maps p law Q).working.taylorOrder) := by
    change Nonempty (OrdinaryTaylorControl (O.family.weaken (PacketRequest.refines_refl _) rfl)
      (sourcePlan X maps p law Q).working.taylorOrder)
    rw [sameCut_family]
    exact jets
  have keepsOut : out.KeepsJoins :=
    ⟨fun a k => keepsO.1 a k, fun a s k u hu hv => keepsO.2 a s k u
      (by rw [(O.family.test a).geometry.common_start]; exact
        ((O.family.test a).commonStart_le_weakenCut weak).trans_lt hu) hv⟩
  exact ⟨out,⟨O.family,O.evaluation,accepted,rfl,HEq.rfl⟩,kept,taylorOut,ordinary,anchors,
    ⟨main,background⟩,response_growth X maps p law reads Q O g,keepsOut⟩

#print axioms controlled

#print axioms admission

end Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial
