import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.Retest.PrefixSupport
/-! # The retained positions inside a change

The passive coordinate and the old last coordinate are exchanged
before solving a regular equation. Every earlier ordinary input and
each free input passes through that exchange. The auxiliary block of
a system is inserted and then eliminated in the final positions.
Source: `05-elimination.tex:48–58,84–98,254–269,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d : ℕ} {i j : InputPlace}

def Instruction.keeps : Instruction → InputPlace → InputPlace → Prop
  | .affine b c L, a, b' => InputPlace.affine b c L a b'
  | .solve (n := l) .., a, b | .restrict l, a, b => a.retained l ∧ a = b
  | _, a, b => a = b

theorem InputPlace.retained_swap (b : Space n) (w u : Space 1) (h : i.retained n) :
    InputPlace.affine (Fin.append (Fin.append b w) u) (Fin.append (Fin.append b u) w)
      (Replacement.swap n) i i := by
  cases i with
  | free l => exact .inl ⟨l, rfl, rfl⟩
  | ordinary l =>
    let t := (⟨l, h⟩ : Fin n).castSucc.castSucc
    have ne₁ : t ≠ Fin.last (n + 1) := by
      intro eq
      have e : l = n + 1 := congrArg Fin.val eq
      change l < n at h
      omega
    have ne₂ : t ≠ (Fin.last n).castSucc := by
      intro eq
      have e : l = n := congrArg Fin.val eq
      change l < n at h
      omega
    apply InputPlace.affine_row (u := t) (v := t)
    · unfold t
      simp only [Fin.castSucc, Fin.append_left]
    · intro x
      change Equiv.piCongrLeft (fun _ : Fin (n + 2) => ℝ)
        (Equiv.swap (Fin.last (n + 1)) (Fin.last n).castSucc) x t = _
      rw [Equiv.piCongrLeft_apply, eq_rec_constant, Equiv.symm_swap,
        Equiv.swap_apply_of_ne_of_ne ne₁ ne₂]

theorem Replacement.withFresh_keeps (b : Space n) (w u : Space 1)
    (f : PacketFormula d (n + 1) m k) (g : PacketFormula (d + 1) (n + 2) m k)
    (h : i.retained n) :
    Follows Instruction.keeps (withFresh b w u f g) i i := by
  have step : i.retained (n + 1) := by
    cases i with
    | free => trivial
    | ordinary => exact Nat.lt_succ_of_lt h
  exact ⟨i, rfl, i, rfl, i, InputPlace.retained_swap b w u h, i, rfl, i, ⟨step, rfl⟩, rfl⟩

theorem follows_stores {α : Type} (step : Instruction → α → α → Prop)
    (idle : ∀ {d n m k} (f : PacketFormula d n m k) x y,
      step (.absorb f) x y ↔ x = y)
    (xs : List Instruction)
    (all : ∀ a ∈ xs, ∃ d n m k, ∃ f : PacketFormula d n m k, a = .absorb f)
    (i j : α) : Follows step xs i j ↔ i = j := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨_, _, _, _, f, rfl⟩ := all a List.mem_cons_self
    have rest := ih (fun x hx => all x (List.mem_cons_of_mem _ hx))
    simp [Follows, idle, rest]

theorem Change.keeps_instructions (c : Change m k)
    (h : Follows Shape.keeps c.shape.toList i j) :
    Follows Instruction.keeps c.instructions i j := by
  cases c with
  | store | narrow | select | adjust =>
    rw [Change.instructions, follows_single]
    exact h
  | affine | restrict =>
    rw [Change.instructions, follows_single]
    exact (follows_single _ _ _ _).mp h
  | regular b z w f | scaling _ b w _ _ _ _ _ | thickness b w _ =>
    obtain ⟨kept, rfl⟩ := (follows_single Shape.keeps _ _ _).mp h
    exact Replacement.withFresh_keeps _ _ _ _ _ kept
  | promotion =>
    obtain ⟨kept, _, rfl⟩ := (follows_single Shape.keeps _ _ _).mp h
    exact ⟨_, rfl, _, rfl, _, ⟨kept, rfl⟩, rfl⟩
  | block d b root fs idx =>
    obtain ⟨kept, rfl⟩ := (follows_single Shape.keeps _ _ _).mp h
    rw [Change.instructions, Replacement.system, Follows]
    refine ⟨_, rfl, (follows_append _ _ _ _ _).mpr ⟨i, ?_, ?_⟩⟩
    · refine (follows_stores _ (fun _ _ _ => Iff.rfl) _ ?_ i i).mpr rfl
      intro a ha
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp ha
      exact ⟨_, _, _, _, _, rfl⟩
    · exact ⟨_, ⟨kept, rfl⟩, rfl⟩

theorem Change.preserves.instructions {cs : List (Change m k)} (path : Change.preserves cs i j) :
    Follows Instruction.keeps (cs.flatMap Change.instructions) i j := by
  unfold Change.preserves at path
  induction cs generalizing i with
  | nil => exact path
  | cons c cs ih =>
    rw [List.flatMap_cons, follows_append]
    have eq : (c :: cs).filterMap Change.shape = c.shape.toList ++ cs.filterMap Change.shape := by
      cases h : c.shape <;> simp [h]
    rw [eq, follows_append] at path
    obtain ⟨l, hi, hj⟩ := path
    exact ⟨l, c.keeps_instructions hi, ih hj⟩

#print axioms InputPlace.retained_swap
#print axioms Change.keeps_instructions
#print axioms Change.preserves.instructions

end Hilbert16.CleanRoom
