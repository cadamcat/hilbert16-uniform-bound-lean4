import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FactorPayment
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.CleanRoom.Realization
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.RequestUnion
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.SourceDemand.CanonicalRequests
import Hilbert16.PacketCalculus.SourceDemand.CapSensitivity
import Hilbert16.PacketCalculus.SourceDemand.Pending.RestrictCapsRefines
import Hilbert16.PacketCalculus.SourceDemand.Pending.RestrictCapsSelf
import Hilbert16.PacketCalculus.SourceDemand.PolynomialRequests
/-! # A common demand for the nullary polynomial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation.Constant

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceDemand Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (r : ℝ)

/-- The nullary polynomial has no additional scalar evaluations.
Its backgrounds and flag are precisely those of the selected
source. Source: `04-calculus.tex:185–196,223–241,245–313`. -/
def datum : PacketData (core C r) :=
  polyOrdinaryPacketData (inputs C) (maps C) (.constant r) law.choose (fun j => Fin.elim0 j)

def mapping : LooseEvaluationMap C (core C r) :=
  polyOrdinaryFullMap (polySourceTuple (inputs C) (maps C)) (.constant r)

def demand (R : PacketRequest m n k b) :=
  polyCapturedBaseRequest (inputs C) (maps C) (.constant r) law.choose R

def raised (R : PacketRequest m n k b) :=
  polyRaised (inputs C) (maps C) (.constant r) law.choose (withUniformCaps R 1 zero_lt_one)

abbrev sourcePlan (R : PacketRequest m n k b) := law.choose.plan (demand C law r R)
abbrev plan (R : PacketRequest m n k b) := (datum C law r).plan R

theorem prepared (R : PacketRequest m n k b) :
    ((mapping C r).prepare (raised C law r R)).Refines (sourcePlan C law r R).working := by
  unfold mapping raised
  rw [polyRaisedPrep_eq]
  exact (restrictCaps_refines_self _ R.maximumJoinEpsilon R.maximumJoinEpsilon_positive).trans
    (sourcePlan C law r R).refines

theorem to_source (R : PacketRequest m n k b) :
    (plan C law r R).working.Refines (sourcePlan C law r R).working := by
  let S := raised C law r R
  change (S.overlay (sourcePlan C law r R).working).Refines (sourcePlan C law r R).working
  exact PacketRequest.overlay_refines_right
    (((mapping C r).refines S).trans (prepared C law r R))

theorem input_refines (R : PacketRequest m n k b) :
    R.Refines (demand C law r R) := by
  let U := withUniformCaps R 1 zero_lt_one
  have more := ((mapping C r).refines _).trans
    (polyPrepared_growthExtension_base (inputs C) (maps C) (.constant r) law.choose U).refines
  exact (polyCapturedControlPlan (inputs C) (.constant r) law.choose R).refines.trans
    (restrictCaps_refines more R.maximumJoinEpsilon R.maximumJoinEpsilon_positive)

theorem input_controls (R : PacketRequest m n k b) :
    (demand C law r R).retainedJoins = R.retainedJoins ∧
    (demand C law r R).angularBufferPowers = R.angularBufferPowers ∧
    (demand C law r R).safeIntervalLength = R.safeIntervalLength ∧
    (demand C law r R).collarWindowConstant = R.collarWindowConstant := by
  have h := polyPrepared_controlsLoose (inputs C) (maps C) (.constant r) law.choose
    (withUniformCaps R 1 zero_lt_one)
  exact ⟨h.retainedJoins,h.angularBufferPowers,h.safeIntervalLength,h.collarWindowConstant⟩

/-- The selected source is ready for all its finite uses before
choosing the controlled family. Source: `04-calculus.tex:46–77,223–241,288–313`. -/
def ready (R Q : PacketRequest m n k b) : Prop :=
  R.Refines Q ∧ law.choose_spec.1.some.ready (demand C law r R) Q

theorem ready_exists (R : PacketRequest m n k b) : ∃ Q, ready C law r R Q := by
  let V := law.choose_spec.1.some
  obtain ⟨Q,h⟩ := V.ready_exists (demand C law r R)
  have he := (V.ready_input_joins _ Q h).trans (input_controls C law r R).1
  exact ⟨finiteRequestUnion Q R,finiteRequestUnion_refines_right Q R,
    V.ready_union_left (demand C law r R) Q R h he.ge⟩

theorem source_ready {R Q : PacketRequest m n k b} (h : ready C law r R Q) :
    law.choose_spec.1.some.ready (demand C law r R) (demand C law r Q) := by
  obtain ⟨joins,buffer,interval,window⟩ := input_controls C law r Q
  exact law.choose_spec.1.some.ready_enlarge _ _ _ h.2 (input_refines C law r Q)
    joins (fun p hp => buffer.symm ▸ hp) interval.le window.symm.le

theorem ready_plan {R Q : PacketRequest m n k b} (h : ready C law r R Q) :
    let D := datum C law r
    R.Refines (D.plan Q).working ∧
    (D.plan Q).working.retainedJoins = R.retainedJoins ∧
    (∀ p ∈ R.angularBufferPowers, p ∈ (D.plan Q).working.angularBufferPowers) ∧
    (D.plan Q).working.safeIntervalLength ≤ R.safeIntervalLength ∧
    R.collarWindowConstant ≤ (D.plan Q).working.collarWindowConstant ∧
    D.coherenceOrder ≤ (D.plan Q).working.jetOrder ∧ PlannedOutputControls D R Q := by
  let V := law.choose_spec.1.some
  have input := source_ready C law r h
  obtain ⟨joins,buffer,interval,window⟩ := input_controls C law r R
  exact ⟨h.1.trans (plan C law r Q).refines,(V.retained_joins _ _ input).trans joins,
    fun p hp => V.buffer_requests _ _ input p (buffer.symm ▸ hp),
    (V.safe_interval _ _ input).trans interval.le,
    window.symm.le.trans (V.collar_window _ _ input),V.order _ _ input,
    V.planned (demand C law r R) Q h.2⟩

#print axioms prepared
#print axioms ready_plan

end Hilbert16.CleanRoom.Calculation.Constant
