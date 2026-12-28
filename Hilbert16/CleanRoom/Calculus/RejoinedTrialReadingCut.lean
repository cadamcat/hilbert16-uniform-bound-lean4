import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.SideRejoinedTrialData
import Hilbert16.CleanRoom.Calculus.WindowReadingCut
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The shorter read of a rejoined trial

Rejoining on a longer interval and then reading at the prescribed cut
retains the rejoined contours, side and determinations on the reading ray.
Source: `03-separation.tex:91–124,149–172`; `04-calculus.tex:34–77,101–127`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {reserve : ℝ} {reserve0 : 0 ≤ reserve}

local notation "Long" => R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right reserve0)

variable {A : ControlledPacketTests F b
  (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right reserve0)) ι}

/-- The rejoined geometry after the reading cut of the same ordinary
test and free path. -/
def RejoinedTrialData.readingCut (D : RejoinedTrialData A) (fit : R.Refines Long) :
    RejoinedTrialData (A.weaken fit rfl) := by
  let cut (i : ι) := D.anchor i - R.backstep
  have early (i : ι) : (D.geometry i).commonStart ≤ cut i := by
    rw [D.start]
    exact sub_le_sub_left (le_add_of_nonneg_right reserve0) _
  refine {
    geometry := fun i => (D.geometry i).restrictStart (cut i) (early i)
    anchor := D.anchor
    later := D.later
    start := fun _ => rfl
    order := D.order
    weight := D.weight
    angles := D.angles
    inside := ?_
    determination := D.determination
    power := D.power
    polylog := D.polylog
    buffer := D.buffer
    constant := D.constant
    constant_le := D.constant_le
    modulus := D.modulus
    errors := fun i u hf => D.errors i u ((sub_le_sub_left (le_add_of_nonneg_right reserve0) _).trans hf) }
  intro i sign j z mem
  have retained : z ∈ ((D.geometry i).room sign j).domain ∧ cut i < z.re := by
    change z ∈ (((D.geometry i).restrictStart (cut i) (early i)).room sign j).domain at mem
    rw [AngularGeometry.restrictStart_domain] at mem
    exact mem
  have late : (A.test i).workingAnchor - R.backstep < z.re :=
    (sub_le_sub_right (D.later i) R.backstep).trans_lt retained.2
  exact (A.test i).mem_weaken_domain fit (D.inside i sign j retained.1) late

/-- The selected short rejoined family is the literal cut of the long
rejoin, including the family's thresholds and ordinary controls. -/
theorem RejoinedTrialData.readingCut_family (D : RejoinedTrialData A) (fit : R.Refines Long) :
    (D.readingCut (reserve0 := reserve0) fit).family = D.family.weaken fit rfl := by
  rfl

theorem RejoinedTrialData.readingCut_angular (D : RejoinedTrialData A) (fit : R.Refines Long)
    (angular : D.family.InAngularRooms) : (D.readingCut (reserve0 := reserve0) fit).family.InAngularRooms := by
  rw [D.readingCut_family fit]
  exact ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular

/-- The selected side functions survive restriction to the reading cut. -/
def SideRejoinedTrialData.readingCut (D : SideRejoinedTrialData A) (fit : R.Refines Long) :
    SideRejoinedTrialData (A.weaken fit rfl) where
  toRejoinedTrialData := D.toRejoinedTrialData.readingCut (reserve0 := reserve0) fit
  same_side := D.same_side

#print axioms RejoinedTrialData.readingCut
#print axioms RejoinedTrialData.readingCut_family

end Hilbert16.CleanRoom
