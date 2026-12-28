import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCenterPackages.Pending.JointRetainedResponseRestriction
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartPacketSources
/-! # Exact restrictions of the response installed in packet data

The response selected with its restriction witness is carried through the
explicit datum factory's whole-plan, room and response identities.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–122.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {core : PacketCore Tag F n b}

/-- Each literal planned response restricts precisely its supplied tests,
with starts and anchors allowed to depend on the family member.
Source: 03-separation.tex:106–112; 04-calculus.tex:46–77. -/
def PlannedResponseStartRestrictions (D : PacketData core) : Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type)
    (T : ControlledPacketTests F b (D.plan R).working ι)
    (hT : T.Covers (D.plan R).comparisons) (hr : D.familyRooms R ι T)
    (seed : ∀ i, PacketFlagEvaluation core (T.test i)),
    ∃ (start anchor : ι → ℝ), ∀ i,
      PacketTestStartRestriction (T.test i)
        ((D.planned_response R ι T hT hr seed).family.test i) (start i) (anchor i)

/-- The explicit factory installs the same selected response, retaining its
restriction witness through the exact plan and room identities.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–122. -/
theorem plannedResponseStartRestrictions_of_installed
    (D : PacketData core)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R)
    (rooms : ∀ (R : PacketRequest m n k b) (ι : Type),
      ControlledPacketTests F b (plan R).working ι → Prop)
    (response : ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (plan R).working ι),
      T.Covers (plan R).comparisons → rooms R ι T →
      ∀ seed : ∀ i, PacketFlagEvaluation core (T.test i), FlagPacketResponse T seed)
    (hplan : D.plan = plan) (hrooms : HEq D.familyRooms rooms)
    (hresponse : HEq D.planned_response response)
    (restriction : ∀ R ι T hT hr seed, ∃ (start anchor : ι → ℝ), ∀ i,
      PacketTestStartRestriction (T.test i)
        ((response R ι T hT hr seed).family.test i) (start i) (anchor i)) :
    PlannedResponseStartRestrictions D := by
  subst plan
  have hr : D.familyRooms = rooms := eq_of_heq hrooms
  subst rooms
  have hresp : D.planned_response = response := eq_of_heq hresponse
  subst response
  exact restriction

end Hilbert16.RawPackets
