import Hilbert16.CleanRoom.Changes
/-! # The specified replacement coordinate under further lifts -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Promotion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k n m' k' n' : ℕ}

/-- The affine log remainder still uses precisely the same
arguments. Additional ordinary parameters are inserted before
the old block. A free residual is carried by the free embedding.
Source: `05-elimination.tex:100–117,138–155,254–269,305–314,
653–673,970–982`. -/
def retains (p : Promotion n m k) (q : Promotion n' m' k') (free : Fin k → Fin k') : Prop :=
  p.sign = q.sign ∧ p.constant = q.constant ∧
  ∃ σ : Fin (n + 1) ↪ Fin (n' + 1),
    (∀ i, (σ i).val = (n' - n) + i.val) ∧
    (∀ i, q.remainder (σ i) = p.remainder i) ∧
    (∀ j, j ∉ range σ → q.remainder j = 0) ∧
    match p.residual, q.residual with
    | .bounded i, .bounded j => σ i.castSucc = j.castSucc
    | .free i, .free j => free i = j
    | _, _ => False

theorem retains_free {p : Promotion n m k} {q : Promotion n' m' k'}
    {free : Fin k → Fin k'} (h : p.retains q free) {i : Fin k}
    (used : p.residual = .free i) : q.residual = .free (free i) := by
  obtain ⟨_,_,_,_,_,_,residual⟩ := h
  rw [used] at residual
  cases eq : q.residual with
  | bounded j => rw [eq] at residual; exact False.elim residual
  | free j =>
    rw [eq] at residual
    exact congrArg Residual.free (Eq.symm residual)

theorem retains_bounded {p : Promotion n m k} {q : Promotion n' m' k'}
    {free : Fin k → Fin k'} (h : p.retains q free) {i : Fin n}
    (used : p.residual = .bounded i) :
    ∃ j : Fin n', q.residual = .bounded j ∧ j.val = (n' - n) + i.val := by
  obtain ⟨_,_,σ,ord,_,_,residual⟩ := h
  rw [used] at residual
  cases eq : q.residual with
  | bounded j =>
    rw [eq] at residual
    exact ⟨j,rfl,(congrArg Fin.val (Eq.symm residual)).trans (ord _)⟩
  | free j => rw [eq] at residual; exact False.elim residual

#print axioms retains_free
#print axioms retains_bounded

end Hilbert16.CleanRoom.Promotion
