import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledReadyClasses
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Selecting the numerical input of a marked class

The fixed working plan has a positive retained-angle allowance and a
reserve bound. The preparation halves a sufficiently small retained
angle. Doubling just those input angles gives the exact output angle
on each of the requested joins.
Source: `03-separation.tex:91–112,142–147,191–205`;
`04-calculus.tex:34–77,223–241,505–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}

/-- The reserve bound and the retained-angle allowance concern just
one class of finite plans. -/
def ScheduledPlanClasses (D : PacketData C) : Prop :=
  ∀ R : PacketRequest m n k b, ∃ (reserve : ℝ) (cap : Fin m → ℝ), (∀ j, 0 < cap j) ∧
    ∀ U, R.SameBeforeCeiling U →
      (D.plan R).working.SameBeforeCeiling (D.plan U).working ∧ D.familyReserve U ≤ max reserve 0 ∧
      ∀ j ∈ U.retainedJoins, U.maximumJoinEpsilon j ≤ cap j →
        (D.plan U).working.maximumJoinEpsilon j = U.maximumJoinEpsilon j

/-- The selected preparation is fixed within the finite class.
It pays the demand with a factor of two at its retained joins. -/
def ScheduledHalfInputs (S : RoomComplexPathSupply C D) : Prop :=
  ∀ R : PacketRequest m n k b, ∃ (model : PacketRequest m n k b) (cap : Fin m → ℝ), (∀ j, 0 < cap j) ∧
    ∀ U, R.SameBeforeCeiling U → (∀ j ∈ U.retainedJoins, U.maximumJoinEpsilon j ≤ cap j) →
      ∃ Q, S.ready U Q ∧ model.SameBeforeCeiling Q ∧ U.Refines Q ∧
        ∀ j ∈ U.retainedJoins, Q.maximumJoinEpsilon j = U.maximumJoinEpsilon j / 2

open Classical in
theorem ScheduledHalfInputs.readyClasses (input : ScheduledHalfInputs S) (plans : ScheduledPlanClasses D) :
    ScheduledReadyClasses D S := by
  intro R
  obtain ⟨model, small, small0, ready⟩ := input R
  obtain ⟨reserve, cap, pos, serve⟩ := plans model
  refine ⟨(D.plan model).working, reserve, fun j => min (small j / 2) (cap j),
    fun j => lt_min (half_pos (small0 j)) (pos j), ?_⟩
  intro U same below side
  let W : PacketRequest m n k b := { U.raiseSideWeight side with
    maximumJoinEpsilon := fun j => if j ∈ U.retainedJoins then 2 * U.maximumJoinEpsilon j else U.maximumJoinEpsilon j
    maximumJoinEpsilon_positive := fun j => by
      split_ifs
      · exact mul_pos two_pos (U.maximumJoinEpsilon_positive j)
      · exact U.maximumJoinEpsilon_positive j }
  have raises : U.SameBeforeCeiling W := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have double (j : Fin m) (hj : j ∈ U.retainedJoins) : W.maximumJoinEpsilon j = 2 * U.maximumJoinEpsilon j :=
    ite_eq_left hj
  obtain ⟨Q, prepared, chosen, pays, half⟩ := ready W (same.trans raises) fun j hj => by
    rw [double j hj]
    linarith [(le_min_iff.mp (below j)).1]
  obtain ⟨classOfPlan, bounded, keep⟩ := serve Q chosen
  have equality (j : Fin m) (hj : j ∈ U.retainedJoins) : Q.maximumJoinEpsilon j = U.maximumJoinEpsilon j := by
    rw [half j hj, double j hj]
    ring
  have refines : W.Refines (D.plan Q).working := pays.trans (D.plan Q).refines
  have except : U.RefinesExceptAngles W :=
    ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_max_left _ _, fun _ h => h,
      subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩
  have exactAngle (j : Fin m) (hj : j ∈ U.retainedJoins) :
      (D.plan Q).working.maximumJoinEpsilon j = U.maximumJoinEpsilon j :=
    (keep j (pays.2.1 hj) ((equality j hj).trans_le (le_min_iff.mp (below j)).2)).trans (equality j hj)
  refine ⟨W, Q, prepared, except, (except.trans_refines refines).refines ?_,
    (le_max_right _ side).trans refines.exceptAngles.side, classOfPlan, bounded, exactAngle⟩
  intro j
  by_cases hj : j ∈ U.retainedJoins
  · exact (exactAngle j hj).le
  · exact (refines.2.2.2.2.2.1 j).trans_eq (ite_eq_right hj)

#print axioms ScheduledHalfInputs.readyClasses

end Hilbert16.CleanRoom.JointGrowth
