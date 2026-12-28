import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedBeforeFringe
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Restricting the length of a prepared interval
Source: `02-flags.tex:288–322,502–508`; `04-calculus.tex:34–77`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {large small : ℝ} {large0 : 0 ≤ large}

private theorem reserveRefines (small0 : 0 ≤ small) (le : small ≤ large) :
    (R.withBackstep (R.backstep + small) (le_add_of_nonneg_right small0)).Refines
      (R.withBackstep (R.backstep + large) (le_add_of_nonneg_right large0)) :=
  ⟨Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h,
    Set.Subset.rfl, le_rfl, le_rfl, add_le_add_right le _, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h⟩

/-- Restrict the earlier reference to the shorter reserve at the same
reading cut. Its earlier controls continue to hold on the restricted ray. -/
def PreparedBeforeData.smallerReserve (P : PreparedBeforeData A large large0) (small0 : 0 ≤ small)
    (le : small ≤ large) : PreparedBeforeData A small small0 := by
  let fit := reserveRefines (R := R) (large0 := large0) small0 le
  refine {
    reference := P.reference.weaken fit rfl
    angular := ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) P.angular
    sidePower := P.sidePower
    workingAnchor := P.workingAnchor
    freeLog := P.freeLog
    anchor := P.anchor
    marks := P.marks
    backgrounds := P.backgrounds
    usable := ?_
    retainedJoin := P.retainedJoin
    explicit := fun i => (P.explicit i).mono (sub_le_sub_left le _)
    floor := fun i t past => P.floor i t (((P.reference.test i).commonStart_le_weakenCut fit).trans_lt past) }
  intro i sign j z usable
  have kept := P.usable i sign j usable
  refine ⟨(P.reference.test i).mem_weaken_domain fit kept.1 ?_, kept.2⟩
  change (P.reference.test i).workingAnchor - (R.backstep + small) < z.re
  rw [P.workingAnchor i]
  exact (sub_le_sub_left (le_add_of_nonneg_right small0) _).trans_lt ((A.test i).cut_lt_re_of_mem_room usable.1)

theorem PreparedBeforeData.RetainsFringe.smallerReserve {P : PreparedBeforeData A large large0}
    (fringe : P.RetainsFringe) (small0 : 0 ≤ small) (le : small ≤ large) :
    (P.smallerReserve small0 le).RetainsFringe := by
  intro i sign j z here
  have kept := fringe i sign j here
  have usable : z ∈ usablePacketBand (A.test i) sign j := ⟨here.1, here.2.2⟩
  exact ⟨((P.smallerReserve small0 le).usable i sign j usable).1, kept.2⟩

#print axioms PreparedBeforeData.smallerReserve
#print axioms PreparedBeforeData.RetainsFringe.smallerReserve

end Hilbert16.CleanRoom
