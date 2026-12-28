import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.RetainedAffine
/-! # Retained coordinates in corresponding changes

Extra ordinary parameters precede the common inputs. Each pair of
actual changes preserves this offset. The affine rows are transported
by the retained embedding and the residual of each promotion is
carried by the same insertion.
Source: `05-elimination.tex:84–98,233–245,254–269,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k m' k' n n' a b c d t : ℕ} {i j : InputPlace}

theorem InputPlace.shift_injective (t : ℕ) : Function.Injective (shift t) := by
  intro i j h
  cases i <;> cases j <;> simp_all [shift]

theorem InputPlace.retained_shift (le : i.retained n) (size : n' = n + t) :
    (i.shift t).retained n' := by
  cases i with
  | free => trivial
  | ordinary => simp only [retained, shift] at *; omega

theorem InputPlace.affine_shift {u v : Space n} {u' v' : Space n'}
    {L : Space n ≃L[ℝ] Space n} {L' : Space n' ≃L[ℝ] Space n'} {σ : Fin n ↪ Fin n'}
    (order : ∀ l, (σ l).val = (n' - n) + l.val)
    (pair : RetainedAffine σ u v L u' v' L') (size : n' = n + t)
    (step : InputPlace.affine u v L i j) :
    InputPlace.affine u' v' L' (i.shift t) (j.shift t) := by
  rcases step with ⟨l, rfl, rfl⟩ | ⟨x, y, rfl, rfl, eq, row⟩
  · exact .inl ⟨l, rfl, rfl⟩
  have pos (l : Fin n) : (ordinary l.val).shift t = ordinary (σ l).val := by
    rw [shift, order, show n' - n = t by omega]
  rw [pos, pos]
  refine affine_row _ _ _ ((pair.1 x).1.trans (eq.trans (pair.1 y).2.symm)) ?_
  intro z
  rw [pair.2.1]
  exact DFunLike.congr_fun row (z ∘ σ)

theorem Promotion.retains.shift {p : Promotion n m k} {q : Promotion n' m' k'}
    {hk : k = k'} (h : p.retains q (Fin.cast hk)) (size : n' = n + t) :
    (InputPlace.residual p.residual).shift t = InputPlace.residual q.residual := by
  cases old : p.residual with
  | free j => rw [Promotion.retains_free h old]; rfl
  | bounded j =>
    obtain ⟨l, used, pos⟩ := Promotion.retains_bounded h old
    rw [used, InputPlace.residual, InputPlace.shift, InputPlace.residual, pos,
      show n' - n = t by omega]

namespace Shape

variable {s : Shape m k} {s' : Shape m' k'}

theorem lifted.dimensions (pair : s.lifted s') (left : s.fits a b)
    (right : s'.fits c d) (size : c = a + t) : d = b + t := by
  cases s <;> cases s' <;> try exact False.elim pair
  all_goals simp only [fits] at left right; omega

theorem lifted.keeps (pair : s.lifted s') (left : s.fits a b)
    (right : s'.fits c d) (size : c = a + t) (step : s.keeps i j) :
    s'.keeps (i.shift t) (j.shift t) := by
  cases s <;> cases s' <;> try exact False.elim pair
  all_goals simp only [Shape.keeps] at step ⊢
  all_goals simp only [fits] at left right
  all_goals try exact ⟨InputPlace.retained_shift step.1 (by omega), congrArg (InputPlace.shift t) step.2⟩
  · obtain ⟨σ, ord, rows⟩ := pair
    exact InputPlace.affine_shift ord rows (by omega) step
  · obtain ⟨_, hk, used⟩ := pair
    refine ⟨InputPlace.retained_shift step.1 (by omega), ?_, congrArg (InputPlace.shift t) step.2.2⟩
    rw [← used.shift (t := t) (by omega)]
    exact fun h => step.2.1 (InputPlace.shift_injective t h)

theorem follows_lifted {xs : List (Shape m k)} {ys : List (Shape m' k')}
    (pair : List.Forall₂ Shape.lifted xs ys)
    (left : Follows Shape.fits xs a b) (right : Follows Shape.fits ys c d)
    (size : c = a + t) (path : Follows Shape.keeps xs i j) :
    Follows Shape.keeps ys (i.shift t) (j.shift t) := by
  induction pair generalizing a c i with
  | nil => exact congrArg (InputPlace.shift t) (show i = j from path)
  | cons h _ ih =>
    obtain ⟨l, fit, a'⟩ := left
    obtain ⟨r, fit', c'⟩ := right
    obtain ⟨x, step, rest⟩ := path
    exact ⟨x.shift t, h.keeps fit fit' size step, ih a' c' (h.dimensions fit fit' size) rest⟩

#print axioms lifted.keeps
#print axioms follows_lifted

end Shape
end Hilbert16.CleanRoom
