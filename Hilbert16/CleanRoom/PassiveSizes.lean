import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.Retest.PrefixSupport
/-! # The number of ordinary inputs along the structural list

The input arities are recovered from the actual instructions. Passive
insertion followed by the corresponding solve has zero net effect.
A promotion has one fewer ordinary coordinate after the solve.
Source: `05-elimination.tex:84–98,100–115,233–245,254–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k a b : ℕ}

def Instruction.fits : Instruction → ℕ → ℕ → Prop
  | .affine (n := l) .., x, y => x = l ∧ y = l
  | .passive (q := q) .., x, y => y = x + q
  | .solve (n := l) (q := q) .., x, y => x = l + q ∧ y = l
  | .restrict l, x, y => x = l + 1 ∧ y = l
  | _, x, y => x = y

def Shape.fits : Shape m k → ℕ → ℕ → Prop
  | .affine (n := l) .., x, y
  | .block (n := l) .., x, y => x = l ∧ y = l
  | .regular (n := l) .., x, y
  | .scaling (n := l) .., x, y
  | .thickness (n := l) .., x, y => x = l + 1 ∧ y = l + 1
  | .promotion (n := l) .., x, y
  | .restrict l, x, y => x = l + 1 ∧ y = l

theorem Change.fits (c : Change m k) (h : Follows Instruction.fits c.instructions a b) :
    Follows Shape.fits c.shape.toList a b := by
  cases c with
  | store | narrow | select | adjust =>
    rw [Change.instructions, follows_single] at h
    exact h
  | affine | restrict =>
    rw [Change.instructions, follows_single] at h
    exact ⟨_, h, rfl⟩
  | promotion =>
    obtain ⟨_, rfl, _, rfl, _, last, rfl⟩ := h
    exact ⟨_, last, rfl⟩
  | regular | scaling | thickness =>
    simp only [Change.instructions, Replacement.regular, Replacement.thickness, Replacement.withFresh,
      Follows, Instruction.fits] at h
    obtain ⟨_, rfl, _, rfl, _, ⟨size, _⟩, _, rfl, _, ⟨_, final⟩, rfl⟩ := h
    refine ⟨_, ⟨?_, final⟩, rfl⟩
    omega
  | block d c root fs idx =>
    rw [Change.instructions, Replacement.system, Follows] at h
    obtain ⟨l, first, rest⟩ := h
    rw [follows_append] at rest
    obtain ⟨p, stores, last⟩ := rest
    have eq : l = p := by
      refine (follows_stores Instruction.fits (fun _ _ _ => Iff.rfl) _ ?_ l p).mp stores
      intro i hi
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
      exact ⟨_, _, _, _, _, rfl⟩
    rw [follows_single, Instruction.fits] at last
    rw [Instruction.fits] at first
    refine ⟨_, ⟨?_, last.2⟩, rfl⟩
    omega

theorem Change.fits_list (cs : List (Change m k))
    (h : Follows Instruction.fits (cs.flatMap Change.instructions) a b) :
    Follows Shape.fits (cs.filterMap Change.shape) a b := by
  induction cs generalizing a with
  | nil => exact h
  | cons c cs ih =>
    rw [List.flatMap_cons, follows_append] at h
    obtain ⟨l, hi, hj⟩ := h
    have eq : (c :: cs).filterMap Change.shape = c.shape.toList ++ cs.filterMap Change.shape := by
      cases h : c.shape <;> simp [h]
    rw [eq, follows_append]
    exact ⟨l, c.fits hi, ih hj⟩

#print axioms Change.fits_list

end Hilbert16.CleanRoom
