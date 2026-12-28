import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawAppendRequests
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.CleanRoom.Tools.JointLawGrowthReaders
import Hilbert16.CleanRoom.Tools.JointLawSampleLocalRawDomains
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Plan
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Choosing operation plans from a jointly estimated list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus
open Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C} {R W : PacketRequest m n k b}

abbrev DatumFamily (Y : Fin t → FrameAtom C) := ∀ e, PacketData (Y e).core

/-- A request selection of the old list also carries its response on every admitted family. -/
structure RequestSelection (D : DatumFamily Y) (R : PacketRequest m n k b) where
  working : PacketRequest m n k b
  requests : Fin t → PacketRequest m n k b
  fits : ∀ e, ((D e).plan (requests e)).working.Refines working
  order : ∀ e, ((D e).plan (requests e)).working.taylorOrder = working.taylorOrder
  pays : PaysFiniteRequest R working
  asks : ∀ e, R.Refines (requests e)
  normal : ∀ e, NormalRequest (requests e)
  respond : ∀ (ι : Type) (A : ControlledPacketTests F b working ι),
    (∀ e, (A.weaken (fits e) (order e)).Covers ((D e).plan (requests e)).comparisons) →
    (∀ e, (D e).familyRooms (requests e) ι (A.weaken (fits e) (order e))) →
    ∀ seed : ∀ e i, PacketFlagEvaluation (Y e).core (A.test i),
      (∀ e e' i sign j, (seed e i).lift sign j = (seed e' i).lift sign j) →
      SeedCutoffAgreement seed →
      FamilyCapControl A.test → Nonempty (OrdinaryTaylorControl A working.taylorOrder) →
      ∃ far, CommonFar A far ∧ JointResponse A Y seed far R
        (fun e => (D e).uniform_forward_anchors.growthBound)

theorem RequestSelection.refines {D : DatumFamily Y} (S : RequestSelection D R) :
    R.Refines S.working := S.pays.refines

theorem JointLaw.select (old : JointLaw C Y) :
    ∃ D : DatumFamily Y, (∀ e, DatumReceipts (D e)) ∧
      ∀ R, Nonempty (RequestSelection D R) := by
  obtain ⟨D, receipts, oldPlan⟩ := old
  refine ⟨D, receipts, fun R => ?_⟩
  obtain ⟨W, Q, fits, order, pays, asks, normal, respond⟩ := oldPlan R
  exact ⟨⟨W, Q, fits, order, pays, asks, normal, respond⟩⟩

/-- Choose the common working request and the normalized member requests before
admitting the controlled family. -/
structure JointRequestPlan (D : DatumFamily Y) (R : PacketRequest m n k b) where
  working : PacketRequest m n k b
  requests : Fin t → PacketRequest m n k b
  fits : ∀ e, ((D e).plan (requests e)).working.Refines working
  order : ∀ e, ((D e).plan (requests e)).working.taylorOrder = working.taylorOrder
  refines : R.Refines working
  asks : ∀ e, R.Refines (requests e)
  normal : ∀ e, NormalRequest (requests e)

/-- Every admitted family has a response with the growth of the selected datums. -/
def JointRequestPlan.Responds {D : DatumFamily Y} (P : JointRequestPlan D R) : Prop :=
  ∀ (ι : Type) (A : ControlledPacketTests F b P.working ι),
    (∀ e, (A.weaken (P.fits e) (P.order e)).Covers ((D e).plan (P.requests e)).comparisons) →
    (∀ e, (D e).familyRooms (P.requests e) ι (A.weaken (P.fits e) (P.order e))) →
    ∀ seed : ∀ e i, PacketFlagEvaluation (Y e).core (A.test i),
      (∀ e e' i sign j, (seed e i).lift sign j = (seed e' i).lift sign j) →
      FamilyCapControl A.test → Nonempty (OrdinaryTaylorControl A P.working.taylorOrder) →
      ∃ far, CommonFar A far ∧ JointResponse A Y seed far R
        (fun e => (D e).uniform_forward_anchors.growthBound)

/-- An unrestricted response on one finite selection. This stronger premise
also handles flags that differ at copies of the same cutoff function. -/
structure UnmarkedRequestSelection (D : DatumFamily Y) (R : PacketRequest m n k b)
    extends JointRequestPlan D R where
  respond : toJointRequestPlan.Responds

def RequestSelection.toJointRequestPlan {D : DatumFamily Y}
    (source : RequestSelection D R) : JointRequestPlan D R :=
  ⟨source.working, source.requests, source.fits, source.order,
    source.refines, source.asks, source.normal⟩

theorem JointLaw.of_plans (D : DatumFamily Y) (receipts : ∀ e, DatumReceipts (D e))
    (plans : ∀ R, ∃ P : JointRequestPlan D R, PaysFiniteRequest R P.working ∧ P.Responds) :
    JointLaw C Y := by
  refine ⟨D, receipts, fun R => ?_⟩
  obtain ⟨P, paid, respond⟩ := plans R
  refine ⟨P.working, P.requests, P.fits, P.order, paid, P.asks, P.normal, ?_⟩
  intro ι A covers rooms seed lifts _ cap taylor
  exact respond ι A covers rooms seed lifts cap taylor

/-- Fit the output core to the selected working request. Its Taylor order
and finite demands are retained, and the geometry pays both the caller
and the selected source. Source: 03-separation.tex:91–112,142–172,187–205;
04-calculus.tex:34–77,291–354. -/
def workingPlan (Z : PacketCore Tag F n b)
    (R W : PacketRequest m n k b) (h : R.Refines W) : PlannedPacketRequest Z R :=
  let geometry := appendFiniteDemand R [W]
  let caller := (appendFiniteDemand_pays R [W]).1
  let B := framePolyBase id W geometry
  let P := (fittedSourcePlan Z B 1 one_pos).toPlannedPacketRequest
  { P with
    refines := h.trans P.refines
    buffer_requests := fun p hp => P.buffer_requests p (caller.buffers p hp)
    safe_interval := P.safe_interval.trans caller.safe
    collar_window := caller.collar.trans P.collar_window }

theorem workingPlan_fits (Z : PacketCore Tag F n b) (h : R.Refines W) :
    W.Refines (workingPlan Z R W h).working :=
  (fittedSourcePlan Z (framePolyBase id W (appendFiniteDemand R [W])) 1 one_pos).refines

/-- Every chosen source buffer survives, and the output pays its safe
interval and entering-collar window.
Source: 03-separation.tex:142–172,187–205; 04-calculus.tex:34–77. -/
theorem workingPlan_pays_source (Z : PacketCore Tag F n b) (h : R.Refines W) :
    PaysFiniteRequest W (workingPlan Z R W h).working := by
  let geometry := appendFiniteDemand R [W]
  let base := framePolyBase id W geometry
  have source := (appendFiniteDemand_pays R [W]).2 W (List.mem_singleton_self W)
  have pays : PaysFiniteRequest W base :=
    ⟨framePolyBase_refines id W geometry, source.buffers, source.safe, source.collar⟩
  exact pays.trans (plannedRequest_pays (fittedSourcePlan Z base 1 one_pos).toPlannedPacketRequest)

theorem workingPlan_order (Z : PacketCore Tag F n b) (h : R.Refines W) :
    (workingPlan Z R W h).working.taylorOrder = W.taylorOrder := rfl

/-- The polynomial's fitted finite demands are made before seeking an old joint response. -/
def polynomialControl (X : PacketTuple C s) (p : PacketPolynomial s) (R : PacketRequest m n k b) :
    PlannedPacketRequest (framePolyAtom X p).core R :=
  (fittedSourcePlan (framePolyAtom X p).core R 1 one_pos).toPlannedPacketRequest

abbrev datumGrowth (D : DatumFamily Y) (e : Fin t) :=
  (D e).uniform_forward_anchors.growthBound

/-- Query the old list at the full source demand of the fitted output plan. -/
def polynomialSource (X : PacketTuple C s) (p : PacketPolynomial s) (D : DatumFamily Y)
    (context : Fin t) (input : Fin s → Fin t) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  frameJointRequest X p (datumGrowth D ∘ input) (datumGrowth D context)
    (polynomialControl X p R).working

theorem polynomialControl_refines_source (X : PacketTuple C s) (p : PacketPolynomial s)
    (D : DatumFamily Y) (context : Fin t) (input : Fin s → Fin t) (R : PacketRequest m n k b) :
    (polynomialControl X p R).working.Refines (polynomialSource X p D context input R) := by
  let K := (polynomialControl X p R).working
  exact ((polyTransitionClosure_refines X p K).trans
    (polyOrdinarySourceRequest_refines X p (polyTransitionClosure X p K))).trans
      (frameJointRequest_refines_source X p (datumGrowth D ∘ input) (datumGrowth D context) K)

/-- The polynomial plan reads the selected old working request. Its output
working request preserves the old member requests at their common Taylor order. -/
def polynomialPlan (X : PacketTuple C s) (p : PacketPolynomial s) (D : DatumFamily Y)
    (context : Fin t) (input : Fin s → Fin t) (R : PacketRequest m n k b)
    (Q : RequestSelection D (polynomialSource X p D context input R)) :
    PlannedPacketRequest (framePolyAtom X p).core R :=
  workingPlan _ R Q.working
    (((polynomialControl X p R).refines.trans
      (polynomialControl_refines_source X p D context input R)).trans Q.refines)

theorem polynomialPlan_member (X : PacketTuple C s) (p : PacketPolynomial s) (D : DatumFamily Y)
    (context : Fin t) (input : Fin s → Fin t) (R : PacketRequest m n k b)
    (Q : RequestSelection D (polynomialSource X p D context input R)) :
    let P := polynomialPlan X p D context input R Q
    Q.working.Refines P.working ∧ P.working.taylorOrder = Q.working.taylorOrder ∧
      (∀ e, ((D e).plan (Q.requests e)).working.Refines P.working) ∧
      (∀ e, ((D e).plan (Q.requests e)).working.taylorOrder = P.working.taylorOrder) := by
  intro P
  have fit : Q.working.Refines P.working := workingPlan_fits _ _
  have order : P.working.taylorOrder = Q.working.taylorOrder := workingPlan_order _ _
  exact ⟨fit, order, fun e => (Q.fits e).trans fit, fun e => (Q.order e).trans order.symm⟩

#print axioms JointLaw.select
#print axioms JointLaw.of_plans
#print axioms workingPlan_pays_source
#print axioms polynomialPlan_member

end Hilbert16.CleanRoom.JointGrowth
