import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticIncrement
/-! # The coverage of the zero prefixes and of the letters

Take a transition of the output at a prefix `μ` with budget `M`, its retained children below `max 0 M + 1`, and members
with differentiated bounds at their transitions at every member prefix of `μ` at the raised budget, cut canonically.
Where a member's transition is evaluated, its parent and its retained children are (`transition_paid_domains`). The
zero prefix and every parent letter are parents of such transitions, and every next letter is a retained child of one,
or its absent zero child (`PositiveAnalytic.fiberTerms_subset_insert_zero`, `PositiveAnalytic.fiberTerms_zero`). So the
admitted owning fringe lies in the domains of the zero prefixes, of the parent letters and of the next letters, given
the domain of the absent zero child at the member prefixes (`PositiveAnalytic.letter_coverage`).
Source: `03-separation.tex:91–98,132–147`; `04-calculus.tex:141–158,243–306`. -/

noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {O : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι)
  (E : ∀ i q, PacketEvaluation (A.core i) (fam.test q)) (Bd : ∀ i, DifferentiatedPacketBounds fam (E i))

/-- The next letter's label is the child label of its last exponent over its prefix. -/
theorem nextLetter_label {j : Fin m} (l : Retest.FlagExponent (j.val + 1)) :
    (⟨⟨j.val + 1, by omega⟩, exponentCoordinates (j.val + 1) l⟩ : PacketLabel m) =
      PacketLabel.child j (exponentCoordinates j.val (prefixProjection j.val l)) (lastExponent j.val l) := by
  rw [child_label_eq, ← eq_childExponent]

end Hilbert16.CleanRoom.PositiveAnalytic
