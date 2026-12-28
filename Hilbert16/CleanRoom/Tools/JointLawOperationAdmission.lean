import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameGrowthControl
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawAppendRequests
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.FlagPaths.FamilyCapControl
import Hilbert16.FrameMaps.Pending.MapJoint
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Admission along an enlarged operation plan -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus

variable {Tag : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C} {S R W : PacketRequest m n k b}
  {ι : Type}

private theorem later_of_refines (h : R.Refines W) (anchor : ℝ) :
    anchor - W.backstep ≤ anchor - R.backstep :=
  sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 anchor

/-- Restrict ordinary Taylor control along a refinement of equal Taylor order. -/
def weakenTaylor {A : ControlledPacketTests F b W ι}
    (h : R.Refines W) (order : R.taylorOrder = W.taylorOrder)
    (T : OrdinaryTaylorControl A W.taylorOrder) : OrdinaryTaylorControl (A.weaken h order) R.taylorOrder where
  constant := T.constant
  constant_positive := T.constant_positive
  smallJets := T.smallJets
  real_jet_bound i j a ha u hu hf :=
    T.real_jet_bound i j a (ha.trans_eq order) u hu ((later_of_refines h _).trans hf)
  positive_jet_small L i j a ha hM u hu hf hL :=
    T.positive_jet_small L i j a ha (hM.trans_eq order) u hu ((later_of_refines h _).trans hf) hL
  comparison := by
    intro i sign band j u v huv hf
    have result := T.comparison i sign band j u v ((A.test i).weaken_domain_subset h huv)
      ((later_of_refines h _).trans hf)
    simpa only [order, ControlledPacketTests.weaken, PacketTest.weaken, OrdinaryTest.weaken] using result

/-- A family admitted at the enlarged request invokes the old joint response
with the same member requests, shortened tests and original lifts. -/
theorem RequestSelection.respond_weakened {D : DatumFamily Y} (Q : RequestSelection D S)
    (A : ControlledPacketTests F b W ι)
    (fit : Q.working.Refines W) (order : Q.working.taylorOrder = W.taylorOrder)
    (covers : ∀ e, (A.weaken ((Q.fits e).trans fit) ((Q.order e).trans order)).Covers
      ((D e).plan (Q.requests e)).comparisons)
    (rooms : ∀ e, (D e).familyRooms (Q.requests e) ι
      (A.weaken ((Q.fits e).trans fit) ((Q.order e).trans order)))
    (seed : ∀ e i, PacketFlagEvaluation (Y e).core (A.test i))
    (lifts : ∀ e e' i sign j, (seed e i).lift sign j = (seed e' i).lift sign j)
    (cutoffs : SeedCutoffAgreement seed)
    (cap : FamilyCapControl A.test) (taylor : Nonempty (OrdinaryTaylorControl A W.taylorOrder)) :
    ∃ far, CommonFar (A.weaken fit order) far ∧
      JointResponse (A.weaken fit order) Y (fun e i => weakenFlag (seed e i) fit)
        far S (datumGrowth D) := by
  obtain ⟨cov', room'⟩ :=
    append_old_admissions D Q.requests A fit order Q.fits Q.order covers rooms
  exact Q.respond ι (A.weaken fit order) cov' room' _ lifts (cutoffs.weaken fit order)
    (cap.reindex id (fun _ => rfl) (fun i => later_of_refines fit (A.test i).workingAnchor))
    (taylor.map (weakenTaylor fit order))

/-- The monomial's datum reads the Taylor factors from the selected member's
background atlas and prepares the corresponding raised source request. -/
def monomialSource (D : DatumFamily Y) (source : Fin t) (γ : Space m)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  let M := monomialMap (Y source) γ
  M.prepare (M.raised (datumGrowth D source) R)

theorem monomial_refines_source (D : DatumFamily Y) (source : Fin t) (γ : Space m)
    (R : PacketRequest m n k b) : R.Refines (monomialSource D source γ R) :=
  let M := monomialMap (Y source) γ
  (FrameMaps.mjRefines_raise R _).trans (M.refines _)

def monomialPlan (D : DatumFamily Y) (source : Fin t) (γ : Space m)
    (R : PacketRequest m n k b) (Q : RequestSelection D (monomialSource D source γ R)) :
    PlannedPacketRequest (monomialAtom (Y source) γ).core R :=
  workingPlan _ R Q.working ((monomial_refines_source D source γ R).trans Q.refines)

theorem monomialPlan_member (D : DatumFamily Y) (source : Fin t) (γ : Space m)
    (R : PacketRequest m n k b) (Q : RequestSelection D (monomialSource D source γ R)) :
    let P := monomialPlan D source γ R Q
    Q.working.Refines P.working ∧ P.working.taylorOrder = Q.working.taylorOrder ∧
      (∀ e, ((D e).plan (Q.requests e)).working.Refines P.working) ∧
      (∀ e, ((D e).plan (Q.requests e)).working.taylorOrder = P.working.taylorOrder) := by
  intro P
  have fit : Q.working.Refines P.working := workingPlan_fits _ _
  have order : P.working.taylorOrder = Q.working.taylorOrder := workingPlan_order _ _
  exact ⟨fit, order, fun e => (Q.fits e).trans fit, fun e => (Q.order e).trans order.symm⟩

#print axioms RequestSelection.respond_weakened
#print axioms monomialPlan_member

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Hilbert16.FramePolynomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}
  {Y : Fin s → FrameAtom C}

structure PreparedRequestSelection (D : DatumFamily Y) (R : PacketRequest m n k b) where
  working : PacketRequest m n k b
  requests : Fin s → PacketRequest m n k b
  fits : ∀ e, ((D e).plan (requests e)).working.Refines working
  order : ∀ e, ((D e).plan (requests e)).working.taylorOrder = working.taylorOrder
  pays : PaysFiniteRequest R working
  asks : ∀ e, R.Refines (requests e)
  normal : ∀ e, NormalRequest (requests e)
  reserve : ℝ
  reserve_nonnegative : 0 ≤ reserve
  respond : ∀ (ι : Type) (B : ControlledPacketTests F b (replyReferenceRequest working reserve reserve_nonnegative) ι),
    B.InAngularRooms → (∀ e, (D e).carrier.Carries B) →
    let A := B.weaken (refines_replyReference working reserve_nonnegative) rfl
    (∀ e, (A.weaken (fits e) (order e)).Covers ((D e).plan (requests e)).comparisons) →
    (∀ e, (D e).familyRooms (requests e) ι (A.weaken (fits e) (order e))) →
    ∀ seed : ∀ e i, PacketFlagEvaluation (Y e).core (A.test i),
      (∀ e e' i sign j, (seed e i).lift sign j = (seed e' i).lift sign j) →
      SeedCutoffAgreement seed →
      FamilyCapControl A.test → Nonempty (OrdinaryTaylorControl A working.taylorOrder) →
      ∃ far, CommonFar A far ∧ JointResponse A Y seed far R
        (fun e => (D e).uniform_forward_anchors.growthBound)

/-- An already selected joint request has reserve zero. -/
def requestSelection_zero {D : DatumFamily Y} (S : RequestSelection D R) : PreparedRequestSelection D R where
  working := S.working
  requests := S.requests
  fits := S.fits
  order := S.order
  pays := S.pays
  asks := S.asks
  normal := S.normal
  reserve := 0
  reserve_nonnegative := le_rfl
  respond ι reference _ _ := S.respond ι
    (reference.weaken (refines_replyReference S.working (reserve := 0) le_rfl) rfl)

def PreparedJointLaw (C : PacketCore Tag F n b) (Y : Fin s → FrameAtom C) : Prop :=
  ∃ D : ∀ e, PacketData (Y e).core, (∀ e, DatumReceipts (D e)) ∧
    ∀ R : PacketRequest m n k b, ∃ (W : PacketRequest m n k b) (Q : Fin s → PacketRequest m n k b)
      (reserve : ℝ) (nonnegative : 0 ≤ reserve)
      (fits : ∀ e, ((D e).plan (Q e)).working.Refines W)
      (taylor : ∀ e, ((D e).plan (Q e)).working.taylorOrder = W.taylorOrder),
      PaysFiniteRequest R W ∧ (∀ e, R.Refines (Q e)) ∧ (∀ e, NormalRequest (Q e)) ∧
      ∀ (ι : Type) (B : ControlledPacketTests F b (replyReferenceRequest W reserve nonnegative) ι),
        B.InAngularRooms → (∀ e, (D e).carrier.Carries B) →
        let A := B.weaken (refines_replyReference W nonnegative) rfl
        (∀ e, (A.weaken (fits e) (taylor e)).Covers ((D e).plan (Q e)).comparisons) →
        (∀ e, (D e).familyRooms (Q e) ι (A.weaken (fits e) (taylor e))) →
        ∀ seed : ∀ e i, PacketFlagEvaluation (Y e).core (A.test i),
          (∀ e e' i sign j, (seed e i).lift sign j = (seed e' i).lift sign j) →
          SeedCutoffAgreement seed →
          Blueprint.FamilyCapControl A.test → Nonempty (OrdinaryTaylorControl A W.taylorOrder) →
          ∃ far : RateThreshold m, CommonFar A far ∧
            JointResponse A Y seed far R (fun e => (D e).uniform_forward_anchors.growthBound)

/-- The joint law provides a reserved response with reserve zero. -/
theorem jointLaw_zero (old : JointLaw C Y) : PreparedJointLaw C Y := by
  obtain ⟨D, receipts, oldPlan⟩ := old
  refine ⟨D, receipts, fun R => ?_⟩
  obtain ⟨W, Q, fits, order, pays, asks, normal, respond⟩ := oldPlan R
  exact ⟨W, Q, 0, le_rfl, fits, order, pays, asks, normal, fun ι reference _ _ =>
    respond ι (reference.weaken (refines_replyReference W (reserve := 0) le_rfl) rfl)⟩

/-- The reserved law selects the reading and admission requests before any
family is given. -/
theorem preparedJointLaw_select (law : PreparedJointLaw C Y) :
    ∃ D : DatumFamily Y, (∀ e, DatumReceipts (D e)) ∧ ∀ R, Nonempty (PreparedRequestSelection D R) := by
  obtain ⟨D, receipts, plan⟩ := law
  refine ⟨D, receipts, fun R => ?_⟩
  obtain ⟨W, Q, r, nonnegative, fits, order, pays, asks, normal, respond⟩ := plan R
  exact ⟨⟨W, Q, fits, order, pays, asks, normal, r, nonnegative, respond⟩⟩


variable {D : DatumFamily Y}

/-- The selected admission request, before any family is given. -/
abbrev PreparedRequestSelection.admission (Q : PreparedRequestSelection D R) : PacketRequest m n k b :=
  replyReferenceRequest Q.working Q.reserve Q.reserve_nonnegative

/-- The old response on the literal working cut of a family paying its admission. -/
theorem PreparedRequestSelection.respond_on_admission (Q : PreparedRequestSelection D R)
    (B : ControlledPacketTests F b W ι) (fit : Q.admission.Refines W)
    (order : Q.admission.taylorOrder = W.taylorOrder)
    (angular : B.InAngularRooms) (carried : ∀ e, (D e).carrier.Carries B) :
    let A := B.weaken ((refines_replyReference Q.working Q.reserve_nonnegative).trans fit) order
    ∀ (covers : ∀ e, (A.weaken (Q.fits e) (Q.order e)).Covers ((D e).plan (Q.requests e)).comparisons)
    (rooms : ∀ e, (D e).familyRooms (Q.requests e) ι (A.weaken (Q.fits e) (Q.order e)))
    (seed : ∀ e i, PacketFlagEvaluation (Y e).core (A.test i))
    (lifts : ∀ e e' i sign j, (seed e i).lift sign j = (seed e' i).lift sign j)
    (cutoffs : SeedCutoffAgreement seed)
    (cap : FamilyCapControl A.test) (taylor : Nonempty (OrdinaryTaylorControl A Q.working.taylorOrder)),
    ∃ far, CommonFar A far ∧ JointResponse A Y seed far R (datumGrowth D) := by
  dsimp only
  intro covers rooms seed lifts cutoffs cap taylor
  let A := B.weaken ((refines_replyReference Q.working Q.reserve_nonnegative).trans fit) order
  have read_eq : (B.weaken fit order).weaken (refines_replyReference Q.working Q.reserve_nonnegative) rfl = A :=
    family_weaken_trans B (refines_replyReference Q.working Q.reserve_nonnegative) fit rfl order
  have response := Q.respond ι (B.weaken fit order)
    (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular)
    (fun e => CarriedFamily.weaken (carried e) fit (fun _ => rfl))
  dsimp only at response
  rw [read_eq] at response
  exact response covers rooms seed lifts cutoffs cap taylor

#print axioms requestSelection_zero
#print axioms jointLaw_zero
#print axioms preparedJointLaw_select
#print axioms PreparedRequestSelection.respond_on_admission

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
