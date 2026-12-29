import Hilbert16.CleanRoom.Tools.JointLawAskedFromReplies
/-! # A room of the prepared replies in each class

The requested words and orders fix a prepared room. As the angles of the
class vary, the prepared working box continues to contain that room.
Source: `03-separation.tex:91–147`; `04-calculus.tex:34–77,417–429,494–537`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}

/-- Each fixed class of words and orders prepares the inputs of its replies
in a common smaller room, before the side bound and angles are installed. -/
def PreparedReplyInputsByClass (D : PacketData C) (S : RoomComplexPathSupply C D) : Prop :=
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request → GapTransitionsAtBands request →
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∀ (J : ℕ)
      (E : List (PacketRequest m n k b)) (room : Set (ComplexSpace n)),
    IsOpen room → complexify b ∈ room → ∃ J' : ℕ, J ≤ J' ∧
    ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
      J' ≤ words.jetOrder → J' ≤ words.taylorOrder →
    ∃ (room' : Set (ComplexSpace n)) (bound : ℕ), IsOpen room' ∧ complexify b ∈ room' ∧ ∀ lower : ℝ,
      ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ request' : PacketRequest m n k b, words.SameBeforeCeiling request' →
        (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ ceiling j) →
        ∀ (cut : CleanupTruncations C request') (angle gapBudget η : ℝ), 0 < angle → 0 < gapBudget → 0 < η →
          (∀ t ht hzero, ∀ a ∈ (cut t ht hzero).terms, a < max 0 t.budget + 1) →
          ∃ demand Q : PacketRequest m n k b, room' ⊆ (D.plan Q).working.ordinary.larger ∧
            ReplyInputsAt D S request' cut E room bound lower angle gapBudget η demand Q

/-- Forgetting the ordinary room retains the same prepared inputs. -/
theorem PreparedReplyInputsByClass.below (prepared : PreparedReplyInputsByClass D S) :
    PreparedReplyInputsBelow D S := by
  intro request germ gaps asked J E room opened contains
  obtain ⟨J', le, h⟩ := prepared request germ gaps asked J E room opened contains
  refine ⟨J', le, fun words keeps inside jet taylor => ?_⟩
  obtain ⟨_, bound, _, _, atLower⟩ := h words keeps inside jet taylor
  refine ⟨bound, fun lower => ?_⟩
  obtain ⟨ceiling, positive, inputs⟩ := atLower lower
  refine ⟨ceiling, positive, fun R before small cut angle gap η hangle hgap heta terms => ?_⟩
  obtain ⟨demand, Q, _, paid⟩ := inputs R before small cut angle gap η hangle hgap heta terms
  exact ⟨demand, Q, paid⟩

end Hilbert16.CleanRoom
