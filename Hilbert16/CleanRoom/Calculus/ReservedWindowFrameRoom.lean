import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedWindowFrameLead
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
/-! # A common ordinary room and angular ceiling for the reserved frame classes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
  {order : ℕ} {power : ℝ} {depth : RayDepth C}

/-- The actual selected frame class fixes one lead, room and positive
angle ceiling before the probe chooses its backstep. Every probe keeps
its selected representative, including the ordinary room of its request.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:40–77,795–855`. -/
theorem exists_reservedWindowFrameStarts {Key : Type} (keys : Finset Key)
    (representative : Key → PacketRequest m n k b) (room : Key → Set (ComplexSpace n)) (orders : Key → ℕ)
    (opened : ∀ key ∈ keys, IsOpen (room key)) (germ : ∀ key ∈ keys, complexify b ∈ room key)
    (served : ∀ key ∈ keys, WindowServesRoomsWith C mark order power (room key) depth (orders key) (representative key)) :
    ∃ (lead : ℝ) (near : Set (ComplexSpace n)) (ceiling : Fin m → ℝ),
      0 ≤ lead ∧ IsOpen near ∧ complexify b ∈ near ∧ (∀ j, 0 < ceiling j) ∧
      ∀ key ∈ keys, ∀ W : PacketRequest m n k b,
        (representative key).SameBeforeCeiling W → (∀ j, W.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ side : ℝ, WindowServesStartsAt C mark order power near (orders key) W side lead := by
  classical
  obtain ⟨lead, lead0, all⟩ := exists_reservedWindowFrameLead keys representative room orders served
  let near := ⋂ key : ↥keys, room key
  let normal (j : Fin m) := (∑ key ∈ keys, 1 / (representative key).maximumJoinEpsilon j) + 1
  have nonneg (j : Fin m) (key : Key) (_ : key ∈ keys) : 0 ≤ 1 / (representative key).maximumJoinEpsilon j :=
    (one_div_pos.mpr ((representative key).maximumJoinEpsilon_positive j)).le
  have pos (j : Fin m) : 0 < normal j := by
    dsimp [normal]
    linarith [Finset.sum_nonneg (nonneg j)]
  refine ⟨lead, near, fun j => 1 / normal j, lead0,
    isOpen_iInter_of_finite (fun key : ↥keys => opened key key.2),
    mem_iInter.mpr (fun key : ↥keys => germ key key.2), fun j => one_div_pos.mpr (pos j), ?_⟩
  intro key here W same fits
  have caps (j : Fin m) : 1 / normal j ≤ (representative key).maximumJoinEpsilon j := by
    have bound := Finset.single_le_sum (nonneg j) here
    have large : 1 / (representative key).maximumJoinEpsilon j ≤ normal j :=
      bound.trans (le_add_of_nonneg_right zero_le_one)
    simpa only [one_div_one_div] using
      one_div_le_one_div_of_le (one_div_pos.mpr ((representative key).maximumJoinEpsilon_positive j)) large
  obtain ⟨side, paid, _⟩ := all key here W same fun j => (fits j).trans (caps j)
  have subset : near ⊆ room key := iInter_subset (fun key : ↥keys => room key) (⟨key, here⟩ : ↥keys)
  have service : WindowServesRoomsAt C mark order power near depth (orders key) W side lead :=
    paid.raiseLead le_rfl subset
  exact ⟨side, service.startsAt⟩

#print axioms exists_reservedWindowFrameStarts

end Hilbert16.CleanRoom.JointGrowth
