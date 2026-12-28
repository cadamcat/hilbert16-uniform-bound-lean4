import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ConstantFamilies
import Hilbert16.CleanRoom.ConstantPlan
import Hilbert16.CleanRoom.ConstantResponse
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolyPlannedEstimates
import Hilbert16.PacketCalculus.SourceDemand.PolynomialRequests
import Hilbert16.PacketCalculus.SourceDemand.PolynomialSeeds
/-! # The constant response on the original tested family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation.Constant

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceDemand Hilbert16.InversePackets.DatumEstimates

open private sameCut_family from
  Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (r : ℝ)

/-- The chart's own continuation supplies the selected family,
its ordinary tests and its retained determinations. The constant
uses its polynomial evaluation on precisely these inputs.
Source: `04-calculus.tex:46–77,95–109,223–241,245–313`. -/
theorem controlled (R Q : PacketRequest m n k b) (h : ready C law r R Q)
    (ι : Type) (A : ControlledPacketTests F b (plan C law r Q).working ι)
    (seed : ∀ q, PacketFlagEvaluation (core C r) (A.test q))
    (covers : A.Covers (plan C law r Q).comparisons)
    (selected : (rooms C law r).familyRoom Q ι A)
    (taylor : OrdinaryTaylorControl A (plan C law r Q).working.taylorOrder) :
    ∃ B : FlagPacketResponse A seed,
      (admission C law r).accepts Q ι B.family B.evaluation ∧
      (rooms C law r).familyRoom Q ι B.family ∧
      Nonempty (OrdinaryTaylorControl B.family (plan C law r Q).working.taylorOrder) ∧
      (∀ j, (B.family.test j).ordinary = (A.test j).ordinary) ∧
      (∀ j, (A.test j).workingAnchor ≤ (B.family.test j).workingAnchor) ∧
      PlannedCuts (plan C law r Q) B ∧
      (∀ L, L.GrowthExtension Q → PacketLabelGrowth B.family B.evaluation L
        ((datum C law r).uniform_forward_anchors.growthBound L)) ∧ B.KeepsJoins := by
  let tests : ControlledPacketTests F b (sourcePlan C law r Q).working ι := polyTestsRetype A
  let flags := polynomialSeedToBase (A := inputs C) (p := .constant r) A seed
  obtain ⟨O,accepted,inRoom,jets,ordinary,anchors,cuts,g,keepsO⟩ :=
    law.choose_spec.1.some.controlled_response _ _ (source_ready C law r h) ι
      tests flags covers selected taylor
  obtain ⟨bound,main,background⟩ := response_bounds C law r Q O g cuts
  let weak := to_source C law r Q
  let out : FlagPacketResponse A seed := {
    family := O.family.weaken weak rfl
    evaluation := fun q => evaluate C law r Q (O.evaluation q)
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
      coverAt_preparedOverlayEvaluation (mapping C r).coverage (prepared C law r Q)
        (O.evaluation q) (O.seed_coverage q z time)
    retained_threshold_expressions := O.retained_threshold_expressions
    family_threshold_expressions := O.family_threshold_expressions
    family_ready := O.family_ready
    family_logarithm := fun a s k z hz => O.family_logarithm a s k z
      ((O.family.test a).weaken_domain_subset weak hz)
    full_forward_ray := fun a u hu ready s =>
      (O.family.test a).mem_weaken_domain_of_backstep weak rfl (O.full_forward_ray a u hu ready s)
    lifts := fun q s j =>
      (congrFun (congrFun ((mapping C r).evaluateOverlay_lift (prepared C law r Q)
        (O.evaluation q)) s) j).trans (O.lifts q s j) }
  have kept : (rooms C law r).familyRoom Q ι out.family := by
    change law.choose_spec.1.some.rooms.familyRoom (demand C law r Q) ι
      (O.family.weaken (PacketRequest.refines_refl _) rfl)
    rw [sameCut_family]
    exact inRoom
  have taylorOut : Nonempty (OrdinaryTaylorControl out.family (plan C law r Q).working.taylorOrder) := by
    change Nonempty (OrdinaryTaylorControl (O.family.weaken (PacketRequest.refines_refl _) rfl)
      (sourcePlan C law r Q).working.taylorOrder)
    rw [sameCut_family]
    exact jets
  have keepsOut : out.KeepsJoins :=
    ⟨fun a k => keepsO.1 a k, fun a s k u hu hv => keepsO.2 a s k u
      (by rw [(O.family.test a).geometry.common_start]; exact
        ((O.family.test a).commonStart_le_weakenCut weak).trans_lt hu) hv⟩
  exact ⟨out,⟨O.family,O.evaluation,accepted,rfl,HEq.rfl⟩,kept,taylorOut,ordinary,anchors,
    ⟨main,background⟩,response_growth C law r Q O g,keepsOut⟩

#print axioms controlled

end Hilbert16.CleanRoom.Calculation.Constant
