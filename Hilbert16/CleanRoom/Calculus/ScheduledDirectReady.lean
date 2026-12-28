import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledReadySelection
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawFiniteComplexInputPreparation
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.CleanRoom.Tools.JointLawFiniteNativeReady
import Hilbert16.CleanRoom.Tools.JointLawFrameContinuation
import Hilbert16.CleanRoom.Tools.JointLawFrameReplyInputs
import Hilbert16.CleanRoom.Tools.JointLawServedLift
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.PlannedOutput
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The finite input of a scheduled interpolation

Pay the output plan, its smaller ordinary room, and the extra
jets, side weight and time needed to read the earlier reference.
At each retained join the input angle is half the output angle
as soon as both applications of the plan preserve that angle.
Source: `03-separation.tex:91–147,191–205,1211–1287`,
`04-calculus.tex:34–77,199–241,663–817,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} (D : PacketData C)
  (jets : PacketRequest m n k b → ℕ) (side back : PacketRequest m n k b → ℝ)

namespace DirectPreparation

private abbrev working (R : PacketRequest m n k b) := (D.plan R).working
private abbrev raisedDemand (R : PacketRequest m n k b) :=
  frameRaisedDemand (working D R) (jets R) (side R) (back R) D.coherenceOrder
private abbrev innerDemand (R : PacketRequest m n k b) :=
  (working D R).withRoom (innerRoom (working D R).ordinary)

local notation "W" => working D
local notation "raised" => raisedDemand D jets side back
local notation "inner" => innerDemand D

def Ready (R Q : PacketRequest m n k b) : Prop :=
  PaysFiniteRequest (W R) Q ∧ PaysFiniteRequest (raised R) Q ∧ PaysFiniteRequest (inner R) Q

def demand (R : PacketRequest m n k b) :=
  appendFiniteDemand ((plannedInputPreparation D).demand R) [W R, raised R, inner R]

theorem offers (R : PacketRequest m n k b) :
    PaysFiniteRequest R (demand D jets side back R) ∧
    (demand D jets side back R).retainedJoins = R.retainedJoins ∧
    ∀ Q, PaysFiniteRequest (demand D jets side back R) Q → Q.retainedJoins = R.retainedJoins →
      plannedComplexRetargetingReady D R Q ∧ Ready D jets side back R Q := by
  let base := plannedInputPreparation D
  obtain ⟨keeps, pays⟩ := appendFiniteDemand_pays (base.demand R) [W R, raised R, inner R]
  have joins : (demand D jets side back R).retainedJoins = R.retainedJoins := by
    refine (appendFiniteDemand_retainedJoins _ fun U used => ?_).trans (base.joins R)
    rw [base.joins R]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl | rfl <;> exact (D.availability.initial_joins R).le
  refine ⟨(base.pays R).trans keeps, joins, fun Q paid same => ?_⟩
  exact ⟨(base.prepared R Q (keeps.trans paid) same).1, (pays _ List.mem_cons_self).trans paid,
    (pays _ (List.mem_cons_of_mem _ List.mem_cons_self)).trans paid,
    (pays _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).trans paid⟩

def preparation : FiniteComplexInputPreparation D (Ready D jets side back) where
  demand := demand D jets side back
  pays R := (offers D jets side back R).1
  joins R := (offers D jets side back R).2.1
  prepared R := (offers D jets side back R).2.2

variable {D jets}

theorem shape (classes : ScheduledPlanClasses D)
    (stable : ∀ {R Q}, R.SameBeforeCeiling Q → jets Q = jets R)
    {R Q : PacketRequest m n k b} (same : R.SameBeforeCeiling Q) :
    (demand D jets side back R).SameBeforeCeiling (demand D jets side back Q) := by
  obtain ⟨_, _, _, read⟩ := classes R
  have plans := (read Q same).1
  obtain ⟨_, _, _, repeatPlan⟩ := classes (W R)
  have plans₂ := (repeatPlan (W Q) plans).1
  have innerEq : (inner R).SameBeforeCeiling (inner Q) :=
    ⟨plans.labels, plans.retainedJoins, plans.domainUses, plans.derivatives, plans.transitions,
      plans.normalizations, plans.jetOrder, plans.taylorOrder, plans.angularBufferPowers,
      plans.safeIntervalLength, plans.collarWindowConstant, congrArg innerRoom plans.ordinary,
      plans.ordinaryDomainRequirements⟩
  exact appendFiniteDemand_sameBeforeCeiling (plannedInterpolationRequest_sameBeforeCeiling D plans plans₂ 0)
    (.cons plans (.cons (frameRaisedDemand_sameBeforeCeiling plans (stable same) _ _ _ _ D.coherenceOrder)
      (.cons innerEq .nil)))

theorem half {S : RoomComplexPathSupply C D} (classes : ScheduledPlanClasses D)
    (stable : ∀ {R Q}, R.SameBeforeCeiling Q → jets Q = jets R)
    (ready : ∀ R Q, (preparation D jets side back).ready R Q → S.ready R Q) :
    ScheduledHalfInputs S := by
  intro R
  obtain ⟨_, first, first0, one⟩ := classes R
  obtain ⟨_, second, second0, two⟩ := classes (W R)
  refine ⟨demand D jets side back R, fun j => min (first j) (second j),
    fun j => lt_min (first0 j) (second0 j), fun Q same small => ?_⟩
  let x := demand D jets side back Q
  obtain ⟨paid, joined, _⟩ := offers D jets side back Q
  have input : (preparation D jets side back).ready Q x :=
    ⟨⟨x.refines_refl, fun _ h => h, le_rfl, le_rfl⟩, joined⟩
  refine ⟨x, ready _ _ input, shape side back classes stable same, paid.refines, fun j hj => ?_⟩
  obtain ⟨low, high⟩ := le_min_iff.mp (small j hj)
  have w := (one Q same).2.2 j hj low
  have ww := (two (W Q) (one Q same).1).2.2 j ((D.plan Q).refines.2.1 hj) (w.trans_le high)
  have narrow := ((preparation D jets side back).readiness input).2.2.1.refines.2.2.2.2.2.1 j
  change x.maximumJoinEpsilon j ≤ (W Q).maximumJoinEpsilon j / 2 at narrow
  refine le_antisymm (narrow.trans_eq (congrArg (· / 2) w)) ?_
  unfold x demand
  refine le_appendFiniteDemand_angle ?_ ?_
  · change Q.maximumJoinEpsilon j / 2 ≤ (W (W Q)).maximumJoinEpsilon j
    rw [ww, w]
    exact half_le_self (Q.maximumJoinEpsilon_positive j).le
  intro U hU
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl | rfl
  · exact (half_le_self (Q.maximumJoinEpsilon_positive j).le).trans_eq w.symm
  · exact (congrArg (· / 2) w.symm).le
  · exact (half_le_self (Q.maximumJoinEpsilon_positive j).le).trans_eq w.symm

#print axioms preparation
#print axioms shape
#print axioms half

end DirectPreparation

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
