import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
/-! # Admission along an enlarged operation plan -/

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

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Hilbert16.FramePolynomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}
  {Y : Fin s → FrameAtom C}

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

variable {D : DatumFamily Y}

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
