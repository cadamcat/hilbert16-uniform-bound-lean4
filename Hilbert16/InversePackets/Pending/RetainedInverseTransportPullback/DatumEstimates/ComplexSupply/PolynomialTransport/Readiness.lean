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
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Inputs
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
import Hilbert16.PacketCalculus.SourceDemand.PolynomialPlan
import Hilbert16.PacketCalculus.SourceDemand.PolynomialRequests
/-! # Captured demands for polynomial continuation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceDemand Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} (X : PacketTuple C s)
  (maps : ∀ i, LooseEvaluationMap C (X.core i)) (p : PacketPolynomial s) (law : ComplexDatumLaw C)
  (reads : ∀ i, PreparationReadsWords (maps i).prepare)

/-- The selected source datum equips the exact polynomial core at
its captured base requests. Source: `04-calculus.tex:223–241,245–313`. -/
def datum : PacketData (polyOrdinaryTerminalCore X p) :=
  polyOrdinaryPacketData X maps p law.choose reads

def mapping : LooseEvaluationMap C (polyOrdinaryTerminalCore X p) :=
  polyOrdinaryFullMap (polySourceTuple X maps) p

def demand (R : PacketRequest m n k b) :=
  polyCapturedBaseRequest X maps p law.choose R

def raised (R : PacketRequest m n k b) :=
  polyRaised X maps p law.choose (withUniformCaps R 1 zero_lt_one)

abbrev sourcePlan (R : PacketRequest m n k b) := law.choose.plan (demand X maps p law R)
abbrev plan (R : PacketRequest m n k b) := polyCapturedPreparedPlan X maps p law.choose R

theorem prepared (R : PacketRequest m n k b) :
    ((mapping X maps p).prepare (raised X maps p law R)).Refines (sourcePlan X maps p law R).working := by
  unfold mapping raised
  rw [polyRaisedPrep_eq]
  exact (restrictCaps_refines_self _ R.maximumJoinEpsilon R.maximumJoinEpsilon_positive).trans
    (sourcePlan X maps p law R).refines

theorem to_source (R : PacketRequest m n k b) :
    (plan X maps p law R).working.Refines (sourcePlan X maps p law R).working := by
  let S := raised X maps p law R
  change (S.overlay (sourcePlan X maps p law R).working).Refines (sourcePlan X maps p law R).working
  exact PacketRequest.overlay_refines_right
    (((mapping X maps p).refines S).trans (prepared X maps p law R))

theorem input_refines (R : PacketRequest m n k b) :
    R.Refines (demand X maps p law R) := by
  let U := withUniformCaps R 1 zero_lt_one
  have more := ((mapping X maps p).refines _).trans
    (polyPrepared_growthExtension_base X maps p law.choose U).refines
  exact (polyCapturedControlPlan X p law.choose R).refines.trans
    (restrictCaps_refines more R.maximumJoinEpsilon R.maximumJoinEpsilon_positive)

theorem input_controls (R : PacketRequest m n k b) :
    (demand X maps p law R).retainedJoins = R.retainedJoins ∧
    (demand X maps p law R).angularBufferPowers = R.angularBufferPowers ∧
    (demand X maps p law R).safeIntervalLength = R.safeIntervalLength ∧
    (demand X maps p law R).collarWindowConstant = R.collarWindowConstant := by
  have h := polyPrepared_controlsLoose X maps p law.choose
    (withUniformCaps R 1 zero_lt_one)
  exact ⟨h.retainedJoins,h.angularBufferPowers,h.safeIntervalLength,h.collarWindowConstant⟩

/-- The selected source is ready for all its finite uses before
choosing the controlled family. Source: `04-calculus.tex:46–77,223–241,288–313`. -/
def ready (R Q : PacketRequest m n k b) : Prop :=
  R.Refines Q ∧ law.choose_spec.1.some.ready (demand X maps p law R) Q

theorem ready_exists (R : PacketRequest m n k b) : ∃ Q, ready X maps p law R Q := by
  let V := law.choose_spec.1.some
  obtain ⟨Q,h⟩ := V.ready_exists (demand X maps p law R)
  have he := (V.ready_input_joins _ Q h).trans (input_controls X maps p law R).1
  exact ⟨finiteRequestUnion Q R,finiteRequestUnion_refines_right Q R,
    V.ready_union_left (demand X maps p law R) Q R h he.ge⟩

theorem source_ready {R Q : PacketRequest m n k b} (h : ready X maps p law R Q) :
    law.choose_spec.1.some.ready (demand X maps p law R) (demand X maps p law Q) := by
  obtain ⟨joins,buffer,interval,window⟩ := input_controls X maps p law Q
  exact law.choose_spec.1.some.ready_enlarge _ _ _ h.2 (input_refines X maps p law Q)
    joins (fun p hp => buffer.symm ▸ hp) interval.le window.symm.le

theorem ready_plan {R Q : PacketRequest m n k b} (h : ready X maps p law R Q) :
    let D := datum X maps p law reads
    R.Refines (D.plan Q).working ∧
    (D.plan Q).working.retainedJoins = R.retainedJoins ∧
    (∀ p ∈ R.angularBufferPowers, p ∈ (D.plan Q).working.angularBufferPowers) ∧
    (D.plan Q).working.safeIntervalLength ≤ R.safeIntervalLength ∧
    R.collarWindowConstant ≤ (D.plan Q).working.collarWindowConstant ∧
    D.coherenceOrder ≤ (D.plan Q).working.jetOrder ∧ PlannedOutputControls D R Q := by
  let V := law.choose_spec.1.some
  have input := source_ready X maps p law h
  obtain ⟨joins,buffer,interval,window⟩ := input_controls X maps p law R
  exact ⟨h.1.trans (plan X maps p law Q).refines,(V.retained_joins _ _ input).trans joins,
    fun p hp => V.buffer_requests _ _ input p (buffer.symm ▸ hp),
    (V.safe_interval _ _ input).trans interval.le,
    window.symm.le.trans (V.collar_window _ _ input),V.order _ _ input,
    V.planned (demand X maps p law R) Q h.2⟩

#print axioms prepared
#print axioms ready_plan

end Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial
