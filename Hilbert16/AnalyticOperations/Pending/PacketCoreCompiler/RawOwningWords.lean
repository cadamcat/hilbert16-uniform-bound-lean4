import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.OwningExponentWords
/-! # Original reachable raw Taylor words at an owning zero prefix -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set
open scoped BigOperators

/-- Reachability of a child retains both its entire preceding path and
its membership in the actual child set at that path. -/
theorem reachableRawPrefix_snoc_iff {m n : ℕ} {b : Space n}
    (T : PacketTree m n b) (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ) :
    reachableRawPrefix T sign (by omega : j.val + 1 ≤ m) (Fin.snoc α a) ↔
      reachableRawPrefix T sign (Nat.le_of_lt j.isLt) α ∧ a ∈ T.children sign j α := by
  constructor
  · intro h
    exact ⟨by simpa only [Fin.init_snoc] using reachableRawPrefix_init T sign h,
      by simpa only [Fin.snoc_last, Fin.init_snoc] using reachableRawPrefix_last T sign h⟩
  · rintro ⟨hα, ha⟩ i
    refine Fin.lastCases (n := j.val) ?_ (fun (i : Fin j.val) => ?_) i
    · have hp : (fun l : Fin j.val => (Fin.snoc α a : Space (j.val + 1))
          (⟨l.val, by omega⟩ : Fin (j.val + 1))) = α := by
        funext l
        exact Fin.snoc_castSucc (α := fun _ : Fin (j.val + 1) => ℝ) a α l
      change (T.children sign j (fun l : Fin j.val =>
        (Fin.snoc α a : Space (j.val + 1)) ⟨l.val, by omega⟩))
          ((Fin.snoc α a : Space (j.val + 1)) (Fin.last j.val))
      rw [Fin.snoc_last, hp]
      exact ha
    · have hp : (fun l : Fin i.val => (Fin.snoc α a : Space (j.val + 1))
          (⟨l.val, by omega⟩ : Fin (j.val + 1))) =
          (fun l : Fin i.val => α (⟨l.val, lt_trans l.isLt i.isLt⟩ : Fin j.val)) := by
        funext l
        exact Fin.snoc_castSucc (α := fun _ : Fin (j.val + 1) => ℝ) a α
          ⟨l.val, lt_trans l.isLt i.isLt⟩
      change (T.children sign ⟨i.val, lt_trans i.isLt j.isLt⟩
        (fun l : Fin i.val => (Fin.snoc α a : Space (j.val + 1)) ⟨l.val, by omega⟩))
          ((Fin.snoc α a : Space (j.val + 1)) i.castSucc)
      rw [Fin.snoc_castSucc, hp]
      exact hα i

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {sign : Bool} {j : Fin m} {a : ℝ}

end Hilbert16.AnalyticOperations
