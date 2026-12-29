import Hilbert16.CleanRoom.Calculus.NumberEarlierTerms
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.TerminalDonorOnTail
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.NumberNewJoinError
import Hilbert16.CleanRoom.Calculus.TerminalChildOldJoinClock
import Hilbert16.CleanRoom.Calculus.TerminalRequestSchedule
import Hilbert16.CleanRoom.Calculus.SuccessorDelaysTail
/-! # A tracked advance past one band

Before using the family, prepare the answers of the earlier children
and then the answer which retains the selected child. Their numerical
clock and distance allowances serve every exact tracked input.
Source: `03-separation.tex:91–112,142–172,1065–1116,1211–1287,1335–1427`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The selected exponent has a positive gap to the finitely many larger
children of either sign that its transition reads. -/
theorem childGapAt (p : Fin m) (ell : Space m) (a : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → a < t →
      t < max 0 (childBudget a) + 1 → a + δ ≤ t := by
  let maxTerm := max 0 (childBudget a) + 1
  let above := ((C.tree.children true p (prefixCoefficients ell p) ∪
    C.tree.children false p (prefixCoefficients ell p)) ∩ Iic maxTerm) ∩ Ioi a
  have finite : above.Finite := by
    apply ((C.tree.children_left_finite true p (prefixCoefficients ell p) maxTerm).union
      (C.tree.children_left_finite false p (prefixCoefficients ell p) maxTerm)).subset
    intro t ht
    obtain ⟨⟨hs, hle⟩, _⟩ := ht
    exact hs.elim (fun h => Or.inl ⟨h, hle⟩) (fun h => Or.inr ⟨h, hle⟩)
  obtain ⟨δ, pos, below⟩ := exists_pos_le_on finite (fun t => t - a) (fun t ht => sub_pos.mpr ht.2)
  refine ⟨δ, pos, ?_⟩
  intro sign t ht hta hmax
  have h : t ∈ above := ⟨⟨by cases sign <;> first | exact Or.inl ht | exact Or.inr ht, hmax.le⟩, hta⟩
  linarith [below t h]

namespace JointGrowth.OwnAnswers

variable {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service}

local notation "H" => (P.trackedHistories service regime within)

end JointGrowth.OwnAnswers

end Hilbert16.CleanRoom
