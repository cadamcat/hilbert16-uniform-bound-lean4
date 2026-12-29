import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
/-! # Answers below one ceiling at the retained joins

The weaker form of one ceiling before the orders (`RetainedCeilingRooms`): the angles of the retained joins lie below one
common ceiling, the other angles below a ceiling which may depend on the bound of the orders. Rooms below one ceiling
(`OneCeilingRooms`) have this form. The answers of a scalar stay below such ceilings through every later request when the
orders of the later answers are bounded before their angles: the later request keeps the angles of the old joins, which
lie below the common ceiling, and its other angles are lowered to the ceilings of the bound. A later answer after a join
whose orders rise has to lower its free angles to the ceiling of its new orders, so the bound is asked at every answer,
not only at the joinless ones (`ScalarAnswers.JoinlessLaterBounded`).
Source: `03-separation.tex:91–112,132–147,191–204`; `04-calculus.tex:34–39,223–231,494–537,528–534,660–673`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {growth : PacketRequest m n k b → ℝ}

/-- The same request with its angles outside a set of bands lowered to a positive ceiling. -/
def _root_.Hilbert16.Blueprint.PacketRequest.lowerAnglesOutside (R : PacketRequest m n k b) (J : Finset (Fin m))
    (c : Fin m → ℝ) (positive : ∀ j, 0 < c j) : PacketRequest m n k b :=
  { R with
    maximumJoinEpsilon := fun j => if j ∈ J then R.maximumJoinEpsilon j else min (R.maximumJoinEpsilon j) (c j)
    maximumJoinEpsilon_positive := fun j => by
      show 0 < (if j ∈ J then R.maximumJoinEpsilon j else min (R.maximumJoinEpsilon j) (c j))
      by_cases h : j ∈ J
      · rw [if_pos h]
        exact R.maximumJoinEpsilon_positive j
      · rw [if_neg h]
        exact lt_min (R.maximumJoinEpsilon_positive j) (positive j) }

section Lowered

variable (R : PacketRequest m n k b) (J : Finset (Fin m)) (c : Fin m → ℝ) (positive : ∀ j, 0 < c j)

theorem lowerAnglesOutside_le (j : Fin m) :
    (R.lowerAnglesOutside J c positive).maximumJoinEpsilon j ≤ R.maximumJoinEpsilon j := by
  show (if j ∈ J then R.maximumJoinEpsilon j else min (R.maximumJoinEpsilon j) (c j)) ≤ _
  by_cases h : j ∈ J
  · rw [if_pos h]
  · rw [if_neg h]
    exact min_le_left _ _

theorem lowerAnglesOutside_of_mem {j : Fin m} (h : j ∈ J) :
    (R.lowerAnglesOutside J c positive).maximumJoinEpsilon j = R.maximumJoinEpsilon j :=
  if_pos h

theorem lowerAnglesOutside_of_not_mem {j : Fin m} (h : j ∉ J) :
    (R.lowerAnglesOutside J c positive).maximumJoinEpsilon j ≤ c j := by
  show (if j ∈ J then R.maximumJoinEpsilon j else min (R.maximumJoinEpsilon j) (c j)) ≤ _
  rw [if_neg h]
  exact min_le_right _ _

theorem lowerAnglesOutside_sameBeforeCeiling : R.SameBeforeCeiling (R.lowerAnglesOutside J c positive) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pays_lowerAnglesOutside : PaysFiniteRequest R (R.lowerAnglesOutside J c positive) :=
  ⟨⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, lowerAnglesOutside_le R J c positive, fun _ h => h,
    subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩, fun _ h => h, le_rfl, le_rfl⟩

end Lowered

/-- A later request stays later with its angles outside the old joins lowered. -/
theorem later_lowerAnglesOutside {U R : PacketRequest m n k b} (later : LaterRequestExtension U R) (c : Fin m → ℝ)
    (positive : ∀ j, 0 < c j) : LaterRequestExtension U (R.lowerAnglesOutside U.retainedJoins c positive) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩, kept, rest⟩ := later
  exact ⟨⟨h1, h2, h3, h4, h5, fun j => (lowerAnglesOutside_le R _ c positive j).trans (h6 j), h7, h8, h9, h10, h11, h12,
    h13, h14⟩, fun j held => (kept j held).trans_eq (lowerAnglesOutside_of_mem R _ c positive held).symm, rest⟩

namespace ReserveDraft

end ReserveDraft

end Hilbert16.CleanRoom.JointGrowth
