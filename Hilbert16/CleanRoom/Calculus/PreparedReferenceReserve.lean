import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Several shorter readings of one admitted reference

An earlier prepared reference can supply any smaller reserve at the
same reading cut, including the identical band points and fringes.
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
    Set.Subset.rfl, le_rfl, le_rfl, (show R.backstep + small ≤ R.backstep + large from by linarith), Set.Subset.rfl, Set.Subset.rfl, fun _ h => h⟩

/-- All smaller reserves read the same free paths, ordinary functions and
lifts on their common ray. -/
def PreparedReferenceData.smallerReserve (P : PreparedReferenceData A large large0) (small0 : 0 ≤ small)
    (le : small ≤ large) : PreparedReferenceData A small small0 := by
  let fit := reserveRefines (R := R) (large0 := large0) small0 le
  refine {
    reference := P.reference.weaken fit rfl
    workingAnchor := P.workingAnchor
    freeLog := P.freeLog
    anchor := P.anchor
    marks := P.marks
    backgrounds := P.backgrounds
    usable := ?_
    explicit := fun i => (P.explicit i).mono (sub_le_sub_left le _) }
  intro i sign j z usable
  have kept := P.usable i sign j usable
  refine ⟨(P.reference.test i).mem_weaken_domain fit kept.1 ?_, kept.2⟩
  change (P.reference.test i).workingAnchor - (R.backstep + small) < z.re
  rw [P.workingAnchor i]
  exact (sub_le_sub_left (le_add_of_nonneg_right small0) _).trans_lt ((A.test i).cut_lt_re_of_mem_room usable.1)

theorem PreparedReferenceData.smallerReserve_angular (P : PreparedReferenceData A large large0)
    (small0 : 0 ≤ small) (le : small ≤ large) (angular : P.reference.InAngularRooms) :
    (P.smallerReserve small0 le).reference.InAngularRooms :=
  ControlledPacketTests.InAngularRooms.of_refines (reserveRefines (R := R) (large0 := large0) small0 le) (fun _ => rfl) angular

/-- A literal reading is still literal if an intermediate reserve is first
selected for one of the finite requests. -/
theorem PreparedReferenceData.smallerReserve_literal (P : PreparedReferenceData A large large0)
    (small0 : 0 ≤ small) (le : small ≤ large)
    (fit₁ : R.Refines (R.withBackstep (R.backstep + large) (le_add_of_nonneg_right large0)))
    (fit₂ : R.Refines (R.withBackstep (R.backstep + small) (le_add_of_nonneg_right small0)))
    (literal : ∀ i, A.test i = (P.reference.test i).weaken fit₁) :
    ∀ i, A.test i = ((P.smallerReserve small0 le).reference.test i).weaken fit₂ := by
  intro i
  exact (literal i).trans ((P.reference.test i).weaken_trans fit₂ (reserveRefines (R := R) (large0 := large0) small0 le)).symm

/-- At the identical reading cut an angular fringe stays the same when the
larger reference is only restricted in time. -/
theorem PreparedReferenceData.fringe_of_literal (P : PreparedReferenceData A large large0)
    (fit : R.Refines (R.withBackstep (R.backstep + large) (le_add_of_nonneg_right large0)))
    (literal : ∀ i, A.test i = (P.reference.test i).weaken fit) (i : ι) (sign : Bool) (j : Fin m) :
    ((A.test i).geometry.room sign j).fringe ⊆ ((P.reference.test i).geometry.room sign j).fringe := by
  intro z hz
  rw [literal i] at hz
  exact (P.reference.test i).weaken_fringe_subset fit hz

#print axioms PreparedReferenceData.smallerReserve
#print axioms PreparedReferenceData.smallerReserve_angular
#print axioms PreparedReferenceData.smallerReserve_literal
#print axioms PreparedReferenceData.fringe_of_literal

end Hilbert16.CleanRoom
