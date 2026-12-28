import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassivePair
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.Retest.PrefixSupport
/-! # The unconsumed inputs at the first transverse substitution

In a thickness lift the new coordinate passes to the first ordinary
position. In a promotion the old last coordinate is removed and the
designated residual is consumed. All other independent positions
start the paired list with exactly its prescribed offset.
Source: `05-elimination.tex:84–98,100–118,233–245,254–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k e : ℕ}

theorem InputPlace.reorder {b : Space n} {u : Space 1}
    {L : Space (n + 1) ≃L[ℝ] Space (n + 1)}
    (row : ∀ x j, L x (Fin.castSucc j) = x (Fin.succ j))
    {i : InputPlace} (hi : i.retained n) :
    InputPlace.affine (Fin.append b u) (Fin.cons (u 0) b) L i (i.shift 1) := by
  cases i with
  | free j => exact .inl ⟨j, rfl, rfl⟩
  | ordinary j =>
    let l : Fin n := ⟨j, hi⟩
    rw [shift, Nat.add_comm 1 j]
    apply affine_row (u := l.castSucc) (v := l.succ)
    · rw [Fin.cons_succ]
      exact Fin.append_left b u l
    · exact fun x => row x l

theorem Transverse.reorder.opening {mode : Transverse m k e}
    {perm : List (Change m k)} (reorder : mode.reorder perm) (d : ℕ)
    {i : InputPlace} (hi : i.retained n)
    (unused : ∀ {l} (r : ℕ) (b : Space l) (p : Promotion l m k) (ξ : Fin e),
      mode = .promotion r b p ξ → i ≠ InputPlace.residual p.residual)
    {a : ℕ} (size : Follows Shape.fits
      ((mode.withStored d :: perm).filterMap Change.shape) (n + 1) a) :
    a = n + mode.fresh ∧ Follows Shape.keeps
      ((mode.withStored d :: perm).filterMap Change.shape) i (i.shift mode.fresh) := by
  cases mode with
  | thickness b u t =>
    obtain ⟨L, row, _, rfl⟩ := reorder
    simp only [Transverse.withStored, List.filterMap_cons, Change.shape, List.filterMap_nil,
      Follows, Shape.fits] at size
    obtain ⟨_, ⟨eq, _⟩, _, ⟨_, eq'⟩, rfl⟩ := size
    obtain rfl := Nat.succ.inj eq
    exact ⟨eq', i, ⟨hi, rfl⟩, _, InputPlace.reorder row hi, rfl⟩
  | promotion r b p ξ =>
    change perm = [] at reorder
    subst perm
    simp only [Transverse.withStored, List.filterMap_cons, Change.shape, List.filterMap_nil,
      Follows, Shape.fits] at size
    obtain ⟨_, ⟨eq, last⟩, rfl⟩ := size
    obtain rfl := Nat.succ.inj eq
    have same : i = i.shift 0 := by cases i <;> simp [InputPlace.shift]
    exact ⟨last, _, ⟨hi, unused r b p ξ rfl, same⟩, rfl⟩

#print axioms Transverse.reorder.opening

end Hilbert16.CleanRoom
