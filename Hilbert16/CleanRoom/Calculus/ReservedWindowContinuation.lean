import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.Calculus.WindowTrackedLater
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
/-! # The later contour of a bounded window calculation

The later contour keeps the previously chosen angles and uses smaller
angles at fresh joins. Its working orders stay in the reserved range.
Source: `03-separation.tex:91–112,142–147,191–205`; `04-calculus.tex:46–77,95–158`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
  {near : Set (ComplexSpace n)} {order bound : ℕ} {power : ℝ} {cap : Fin m → ℝ}

/-- The common bounded room serves the actual inner contour of a later
answer with its existing retained angles. -/
theorem windowInnerRequest_servesStarts
    (serve : ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
      (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
      ∃ (depth : RayDepth C) (jets : ℕ), WindowServesRoomsWith C mark order power near depth jets Q)
    (W : PacketRequest m n k b) (jet : W.jetOrder ≤ bound) (taylor : W.taylorOrder ≤ bound)
    (capped : ∀ j, W.maximumJoinEpsilon j ≤ cap j) (O : OrdinaryRoom n b)
    (joins : Finset (Fin m)) (side : ℝ) (eps : Fin m → ℝ) (positive : ∀ j, 0 < eps j)
    (held : ∀ j ∈ joins, eps j ≤ W.maximumJoinEpsilon j) :
    ∃ (jets : ℕ) (weight lead : ℝ), 0 ≤ lead ∧ WindowServesStartsAt C mark order power near jets
      (windowInnerRequest W O joins side eps positive) weight lead := by
  let Q := windowInnerRequest W O joins side eps positive
  have angles (j : Fin m) : Q.maximumJoinEpsilon j ≤ cap j := by
    change (if j ∈ joins then eps j else min (W.maximumJoinEpsilon j) (eps j / 2)) ≤ cap j
    split
    · next here => exact (held j here).trans (capped j)
    · exact (min_le_left _ _).trans (capped j)
  obtain ⟨_, jets, lead, lead0, rooms⟩ := serve Q (max_le jet taylor) taylor angles
  obtain ⟨weight, paid⟩ := rooms Q (PacketRequest.SameBeforeCeiling.refl Q) fun _ => le_rfl
  exact ⟨jets, weight, lead, lead0, paid.startsAt⟩

#print axioms windowInnerRequest_servesStarts

end Hilbert16.CleanRoom.JointGrowth
