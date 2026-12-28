import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteCalculation
import Hilbert16.CleanRoom.Calculus.ReservedWindowCalculationEdge
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-!
# Cofinal successors of a certified family

An advance of some members retains the paths and the lifts on the
chosen tail, while taking smaller rooms. Along successive advances the
offsets and the discarded finite heads add.
Source: 03-separation.tex:91–112,1211–1287,1336–1392.
-/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R R' R'' : PacketRequest m n k b}
  {S : ControlledHistoryFamily D R} {T : ControlledHistoryFamily D R'}
  {U : ControlledHistoryFamily D R''}

/-- The reached rooms and selected histories on an indicated tail of the original family. -/
structure CofinalRoomAdvance
    (S : ControlledHistoryFamily D R) (T : ControlledHistoryFamily D R')
    (head : ℕ) (shift : ℝ) : Prop where
  path : ∀ q, SamePacketPath (S.family.test (q + head)) (T.family.test q)
  lift : ∀ q, (T.evaluation q).lift = (S.evaluation (q + head)).lift
  anchor : ∀ q, (T.family.test q).workingAnchor = (S.family.test (q + head)).workingAnchor + shift
  room : ∀ q sign j, ((T.family.test q).geometry.room sign j).domain ⊆
    ((S.family.test (q + head)).geometry.room sign j).domain

theorem CofinalRoomAdvance.of_successor (head : ℕ) {shift : ℝ}
    (move : (S.reindexCofinal (fun q => q + head) (tendsto_add_atTop_nat head)).Successor shift T)
    (room : ∀ q sign j, ((T.family.test q).geometry.room sign j).domain ⊆
      ((S.family.test (q + head)).geometry.room sign j).domain) :
    CofinalRoomAdvance S T head shift :=
  ⟨fun q => (move q).1, fun q => (move q).2.2.1, fun q => (move q).2.1, room⟩

theorem CofinalRoomAdvance.refl (S : ControlledHistoryFamily D R) : CofinalRoomAdvance S S 0 0 :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl, fun _ => (add_zero _).symm,
    fun _ _ _ => Subset.rfl⟩

/-- Two selected tails compose with their literal paths, lifts and rooms. -/
theorem CofinalRoomAdvance.trans {h₁ h₂ : ℕ} {s₁ s₂ : ℝ}
    (first : CofinalRoomAdvance S T h₁ s₁) (second : CofinalRoomAdvance T U h₂ s₂) :
    CofinalRoomAdvance S U (h₂ + h₁) (s₁ + s₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨free₁, log₁, start₁, mark₁, anchor₁, ordinary₁⟩ := first.path (q + h₂)
    obtain ⟨free₂, log₂, start₂, mark₂, anchor₂, ordinary₂⟩ := second.path q
    simpa only [Nat.add_assoc] using
      (show SamePacketPath (S.family.test ((q + h₂) + h₁)) (U.family.test q) from
        ⟨free₁.trans free₂, log₁.trans log₂, start₁.trans start₂, mark₁.trans mark₂,
          anchor₁.trans anchor₂, ordinary₁.trans ordinary₂⟩)
  · intro q
    rw [← Nat.add_assoc]
    exact (second.lift q).trans (first.lift (q + h₂))
  · intro q
    rw [second.anchor q, first.anchor (q + h₂), Nat.add_assoc, add_assoc]
  · intro q sign j
    rw [← Nat.add_assoc]
    exact (second.room q sign j).trans (first.room (q + h₂) sign j)

variable {p : Fin m} {ell : Space m}

/-- The selected working tail inherits the earlier paths, marked inputs
and nested rooms of the advance that reached it. -/
theorem CofinalRoomAdvance.on_working_prefix_tail
    {P Q : TerminalWorkingPrefix D p ell} {head N : ℕ} {shift : ℝ}
    (advance : CofinalRoomAdvance S P.source head shift) (tail : WorkingPrefixTail P Q N) :
    CofinalRoomAdvance S Q.source (N + head) shift := by
  rcases P with ⟨R, old, coupling, window, certified⟩
  rcases Q with ⟨R', next, coupling', window', certified'⟩
  have request := tail.request
  dsimp only at request
  subst R'
  have source := eq_of_heq tail.source
  dsimp only at source
  subst next
  constructor
  · intro i
    rw [← Nat.add_assoc]
    exact advance.path (i + N)
  · intro i
    rw [← Nat.add_assoc]
    exact advance.lift (i + N)
  · intro i
    rw [← Nat.add_assoc]
    exact advance.anchor (i + N)
  · intro i sign j
    rw [← Nat.add_assoc]
    exact advance.room (i + N) sign j

/-- The parent and its selected child are read on the same tail of the
starting family after the earlier-child estimate discards its finite head. -/
theorem CofinalRoomAdvance.working_parent_and_child
    {c : ℝ} {hp : p.val + 1 < m} {P Q : TerminalWorkingPrefix D p ell}
    {P' T' : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c)}
    {head N M : ℕ} {shift delay : ℝ}
    (advance : CofinalRoomAdvance S P.source head shift)
    (child : CofinalRoomAdvance P.source P'.source N delay)
    (parentTail : WorkingPrefixTail P Q (M + N)) (childTail : WorkingPrefixTail P' T' M) :
    CofinalRoomAdvance S Q.source (M + N + head) shift ∧
      CofinalRoomAdvance S T'.source (M + N + head) (shift + delay) := by
  refine ⟨advance.on_working_prefix_tail parentTail, ?_⟩
  simpa only [Nat.add_assoc] using (advance.trans child).on_working_prefix_tail childTail

/-- A realized continuation in nested rooms advances the original test
family on its literal paths and lifts. -/
theorem CofinalRoomAdvance.of_calculationStep {R W : PacketRequest m n k b}
    {old : ControlledHistoryFamily D R} {next : ControlledHistoryFamily D W}
    (step : CalculationStep old next)
    (room : ∀ i sign j, ((next.family.test i).geometry.room sign j).domain ⊆
      ((old.family.test i).geometry.room sign j).domain) :
    ∃ shift : ℝ, 0 ≤ shift ∧ CofinalRoomAdvance old next 0 shift := by
  obtain ⟨shift, positive, _, moved⟩ := step.moves
  refine ⟨shift, positive, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i
    simpa only [Nat.add_zero] using (moved i).1
  · intro i
    simpa only [Nat.add_zero] using (moved i).2.2.1
  · intro i
    simpa only [Nat.add_zero] using (moved i).2.1
  · intro i sign j
    simpa only [Nat.add_zero] using room i sign j

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.CofinalRoomAdvance.trans
#print axioms Hilbert16.CleanRoom.Cleanup.CofinalRoomAdvance.of_calculationStep
