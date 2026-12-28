import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedBefore
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.RequestRooms.AngularRooms
/-! # The prepared reference at a reading fringe
Source: `03-separation.tex:132–147`; `04-calculus.tex:46–77,948–1004`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {reserve : ℝ} {nonnegative : 0 ≤ reserve}

/-- Every point of the reading fringe is a fringe point of the prepared
reference. This is the angular inclusion used in the seam estimate. -/
def PreparedBeforeData.RetainsFringe (P : PreparedBeforeData A reserve nonnegative) : Prop :=
  ∀ i sign j, ((A.test i).geometry.room sign j).fringe ⊆ ((P.reference.test i).geometry.room sign j).fringe

theorem PreparedBeforeData.RetainsFringe.lower {P : PreparedBeforeData A reserve nonnegative}
    (h : P.RetainsFringe) {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (usable : z ∈ usablePacketBand (A.test i) sign j)
    (past : ((A.test i).geometry.room sign j).good z.re -
      ((A.test i).geometry.room sign j).collarWidth z.re < signedHeight sign z) :
    ((P.reference.test i).geometry.room sign j).good z.re -
      ((P.reference.test i).geometry.room sign j).collarWidth z.re < signedHeight sign z :=
  (h i sign j ⟨usable.1, past, usable.2⟩).2.1

/-- Usable inclusion gives fringe inclusion at each retained join, whose
angle and collar were fixed in the earlier preparation. -/
theorem PreparedBeforeData.retainedFringe (P : PreparedBeforeData A reserve nonnegative)
    {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (held : j ∈ R.retainedJoins)
    (fringe : z ∈ ((A.test i).geometry.room sign j).fringe) :
    z ∈ ((P.reference.test i).geometry.room sign j).fringe := by
  have kept := P.usable i sign j (show z ∈ usablePacketBand (A.test i) sign j from ⟨fringe.1, fringe.2.2⟩)
  have past := ((A.test i).cut_lt_re_of_mem_room fringe.1).le
  obtain ⟨good, collar⟩ := (P.retainedJoin i j held).2 sign z.re past
  refine ⟨kept.1, ?_, kept.2⟩
  rw [good, collar]
  exact fringe.2.1

theorem PreparedBeforeData.ofRestriction_retainsFringe
    (B : ControlledPacketTests F b (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)) ι)
    (fit : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)))
    (angular : B.InAngularRooms)
    (explicit : ∀ i, ExplicitRulesTo (B.test i).path ((B.test i).workingAnchor - (R.backstep + reserve)))
    (floor : FloorAfterStarts B) :
    (PreparedBeforeData.ofRestriction nonnegative B fit rfl angular explicit floor).RetainsFringe :=
  fun i _ _ _ here => (B.test i).weaken_fringe_subset fit here

#print axioms PreparedBeforeData.retainedFringe
#print axioms PreparedBeforeData.ofRestriction_retainsFringe

end Hilbert16.CleanRoom
