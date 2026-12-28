import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.WorkingRequests
/-! # Demands with gap transitions at their retained joins

At a retained join the gap of the band to the zero prefix is asked as a zero-prefix transition with a positive budget,
for both signs. A demand gets these transitions by adding them to its list; the labels, the joins, the words, the orders
and the room stay as they are, so two demands which keep their labels still do so with the added transitions.
Source: `03-separation.tex:132–141,263–265`; `04-calculus.tex:494–537,571–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- The zero-prefix transitions with budget one at the given joins, for both signs. -/
def gapTransitionList (held : Finset (Fin m)) : List (TransitionRequest m) :=
  held.toList.flatMap fun j => [true, false].map fun sign => ⟨sign, j, 0, 1⟩

/-- A request asks a zero-prefix transition with a positive budget at every retained join, for both signs.
Source: `04-calculus.tex:494–537,571–573`. -/
def GapTransitionsAtJoins (R : PacketRequest m n k b) : Prop :=
  ∀ sign, ∀ j ∈ R.retainedJoins,
    ∃ t ∈ R.transitions, t.sign = sign ∧ t.band = j ∧ t.prefixValues = 0 ∧ 0 < t.budget

/-- The request with the zero-prefix transitions at its retained joins added. -/
def _root_.Hilbert16.Blueprint.PacketRequest.withGapTransitions (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with transitions := R.transitions ++ gapTransitionList R.retainedJoins }

/-- The request with the added transitions asks the gap at every retained join. -/
theorem withGapTransitions_gaps (R : PacketRequest m n k b) : GapTransitionsAtJoins R.withGapTransitions := by
  intro sign j hj
  refine ⟨⟨sign, j, 0, 1⟩, List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, Finset.mem_toList.mpr hj, ?_⟩),
    rfl, rfl, rfl, one_pos⟩
  cases sign <;> simp

/-- The gaps at every retained join give the gap at the last one. -/
theorem GapTransitionsAtJoins.lastJoin {R : PacketRequest m n k b} (h : GapTransitionsAtJoins R) :
    GapTransitionsAtLastJoin R :=
  fun sign j hj _ => h sign j hj

/-- Two requests which keep their labels keep them with the added transitions. -/
theorem KeepsLabels.withGapTransitions {R R' : PacketRequest m n k b} (h : KeepsLabels R R') :
    KeepsLabels R.withGapTransitions R'.withGapTransitions := by
  obtain ⟨l, r, u, d, t, nz, j, ta, a, s, c, o, odr⟩ := h
  refine ⟨l, r, u, d, ?_, nz, j, ta, a, s, c, o, odr⟩
  change R'.transitions ++ gapTransitionList R'.retainedJoins = R.transitions ++ gapTransitionList R.retainedJoins
  rw [t, r]

/-- The added transitions keep the room requirements at the germ. -/
theorem withGapTransitions_germ {R : PacketRequest m n k b} (germ : OrdinaryRequirementsAtGerm R) :
    OrdinaryRequirementsAtGerm R.withGapTransitions :=
  germ

#print axioms withGapTransitions_gaps
#print axioms GapTransitionsAtJoins.lastJoin
#print axioms KeepsLabels.withGapTransitions
#print axioms withGapTransitions_germ

end Hilbert16.CleanRoom
