import Hilbert16.CleanRoom.Calculus.PreparedBefore
/-! # The prepared reference at a reading fringe
Source: `03-separation.tex:132–147`; `04-calculus.tex:46–77,948–1004`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {reserve : ℝ} {nonnegative : 0 ≤ reserve}

/-- Every point of the reading fringe is a fringe point of the prepared
reference. This is the angular inclusion used in the seam estimate. -/
def PreparedBeforeData.RetainsFringe (P : PreparedBeforeData A reserve nonnegative) : Prop :=
  ∀ i sign j, ((A.test i).geometry.room sign j).fringe ⊆ ((P.reference.test i).geometry.room sign j).fringe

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

end Hilbert16.CleanRoom
