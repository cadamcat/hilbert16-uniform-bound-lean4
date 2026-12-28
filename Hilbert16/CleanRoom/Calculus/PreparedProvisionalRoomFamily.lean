import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.PreparedBefore
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The prepared reading cut of a provisional room family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SheetGraph

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ} {G : SheetGraph X L weight}

/-- Increasing the backstep keeps the remaining request data. -/
theorem windowBackstep_refines (R : PacketRequest m n k b) {reserve : ℝ} (nonnegative : 0 ≤ reserve) :
    R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)) :=
  ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h, subset_rfl,
    le_rfl, le_rfl, le_add_of_nonneg_right nonnegative, subset_rfl, subset_rfl, fun _ h => h⟩

/-- Read a provisional family at the shorter cut of the same request. The
longer family pays the selected reserve, with the same paths and ordinary
tests, and the reading fringes lie in the longer family's fringes.
Source: `02-flags.tex:288–322,480–508`; `04-calculus.tex:40–77,795–812,971–996`. -/
theorem RoomFamily.preparedWindowRestriction {σ : G.SheetRoom} (R : PacketRequest m n k b)
    {reserve : ℝ} (nonnegative : 0 ≤ reserve) {ι : Type}
    (B : ControlledPacketTests F b (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)) ι)
    (family : G.RoomFamily σ B)
    (explicit : ∀ i, ExplicitPath (B.test i).path ((B.test i).workingAnchor - (R.backstep + reserve)))
    (floor : FloorAfterStarts B) :
    let A := B.weaken (windowBackstep_refines R nonnegative) rfl
    ∃ V : PreparedBeforeData A reserve nonnegative,
      V.reference = B ∧ G.RoomFamily σ A ∧
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep)) ∧ FloorAfterStarts A ∧
      ∀ i sign j, ((A.test i).geometry.room sign j).fringe ⊆ ((B.test i).geometry.room sign j).fringe := by
  let Q := R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)
  let wider := windowBackstep_refines R nonnegative
  let A := B.weaken wider rfl
  change ∃ V : PreparedBeforeData A reserve nonnegative, _
  have cut (i : ι) : (B.test i).workingAnchor - Q.backstep ≤ (A.test i).workingAnchor - R.backstep :=
    sub_le_sub_left (le_add_of_nonneg_right nonnegative) _
  let V : PreparedBeforeData A reserve nonnegative :=
    PreparedBeforeData.ofRestriction nonnegative B wider rfl family.angular (fun i => (explicit i).rulesTo) floor
  refine ⟨V, rfl, ⟨family.tuned, ?_, ?_, ?_, ?_, family.powers⟩, ?_, ?_, ?_⟩
  · intro i t past inside
    exact family.references i t ((cut i).trans_lt past) inside
  · intro i t past
    exact family.free i t ((cut i).trans past)
  · exact ControlledPacketTests.InAngularRooms.of_refines wider (fun _ => rfl) family.angular
  · exact family.taylor.map (JointGrowth.weakenTaylor wider rfl)
  · exact fun i => (explicit i).mono (cut i)
  · intro i t past
    apply floor i t
    rw [(B.test i).geometry_backstep]
    exact (cut i).trans_lt past
  · intro i sign j z fringe
    exact (B.test i).weaken_fringe_subset wider fringe

#print axioms RoomFamily.preparedWindowRestriction

end Hilbert16.CleanRoom.SheetGraph
