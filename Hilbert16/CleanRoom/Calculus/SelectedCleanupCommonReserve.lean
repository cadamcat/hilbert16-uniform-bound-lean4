import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
/-! # One earlier backstep for the selected cleanup plans -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint JointGrowth
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
  {order : ℕ} {power : ℝ} {depth : RayDepth C}

/-- At a prescribed extra backstep, each frame keeps its request class
and its previously chosen lead. The side bounds are chosen before the
trial family.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:42–77,223–241,795–869`. -/
theorem exists_cleanupFrames_at_padding {κ : Type} [Fintype κ]
    {K : κ → PacketCore Tag F n b} (D : ∀ i, PacketData (K i))
    (Q key : κ → PacketRequest m n k b) (near : κ → Set (ComplexSpace n))
    (jets : κ → ℕ) (lead : κ → ℝ)
    (serve : ∀ i (T : PacketRequest m n k b), (key i).SameBeforeCeiling T →
      (∀ j, T.maximumJoinEpsilon j ≤ (key i).maximumJoinEpsilon j) →
        ∃ side, WindowServesRoomsAt C mark order power (near i) depth (jets i) T side (lead i))
    (classes : ∀ i, (key i).SameBeforeCeiling ((D i).plan (Q i)).working)
    (angles : ∀ i j, ((D i).plan (Q i)).working.maximumJoinEpsilon j ≤ (key i).maximumJoinEpsilon j)
    (padding : ℝ) (padding0 : 0 ≤ padding) :
    ∃ (side : κ → ℝ) (sideFloor : ℝ), ∀ i, side i ≤ sideFloor ∧
        WindowServesRoomsAt C mark order power (near i) depth (jets i)
          (((D i).plan (Q i)).working.familyAdmission padding padding0) (side i) (lead i) := by
  classical
  let W (i : κ) := ((D i).plan (Q i)).working
  let earlier (i : κ) := (W i).familyAdmission padding padding0
  have same (i : κ) : (W i).SameBeforeCeiling (earlier i) :=
    sameBeforeCeiling_withBackstep (W i) _ (le_add_of_nonneg_right padding0)
  choose side paid using fun i => serve i (earlier i) ((classes i).trans (same i)) (angles i)
  let sideFloor := ∑ i, max 0 (side i)
  have side_le (i : κ) : side i ≤ sideFloor := (le_max_right 0 (side i)).trans
    (Finset.single_le_sum (fun i _ => le_max_left 0 (side i)) (Finset.mem_univ i))
  exact ⟨side, sideFloor, fun i => ⟨side_le i, paid i⟩⟩

/-- Sum the selected datum reserves to obtain one extra backstep
covering every cleanup plan. -/
theorem exists_cleanupFrames_at_commonReserve {κ : Type} [Fintype κ]
    {K : κ → PacketCore Tag F n b} (D : ∀ i, PacketData (K i))
    (Q key : κ → PacketRequest m n k b) (near : κ → Set (ComplexSpace n))
    (jets : κ → ℕ) (lead : κ → ℝ)
    (serve : ∀ i (T : PacketRequest m n k b), (key i).SameBeforeCeiling T →
      (∀ j, T.maximumJoinEpsilon j ≤ (key i).maximumJoinEpsilon j) →
        ∃ side, WindowServesRoomsAt C mark order power (near i) depth (jets i) T side (lead i))
    (classes : ∀ i, (key i).SameBeforeCeiling ((D i).plan (Q i)).working)
    (angles : ∀ i j, ((D i).plan (Q i)).working.maximumJoinEpsilon j ≤ (key i).maximumJoinEpsilon j) :
    ∃ (padding : ℝ) (padding0 : 0 ≤ padding) (side : κ → ℝ) (sideFloor : ℝ),
      ∀ i, (D i).familyReserve (Q i) ≤ padding ∧ side i ≤ sideFloor ∧
        WindowServesRoomsAt C mark order power (near i) depth (jets i)
          (((D i).plan (Q i)).working.familyAdmission padding padding0) (side i) (lead i) := by
  classical
  let r (i : κ) := (D i).familyReserve (Q i)
  have r0 (i : κ) : 0 ≤ r i := (D i).familyReserve_nonnegative (Q i)
  let padding := ∑ i, r i
  have padding0 : 0 ≤ padding := Finset.sum_nonneg fun i _ => r0 i
  have covers (i : κ) : r i ≤ padding := Finset.single_le_sum (fun i _ => r0 i) (Finset.mem_univ i)
  obtain ⟨side, sideFloor, paid⟩ :=
    exists_cleanupFrames_at_padding D Q key near jets lead serve classes angles padding padding0
  exact ⟨padding, padding0, side, sideFloor, fun i => ⟨covers i, paid i⟩⟩

#print axioms exists_cleanupFrames_at_padding
#print axioms exists_cleanupFrames_at_commonReserve

end Hilbert16.CleanRoom
