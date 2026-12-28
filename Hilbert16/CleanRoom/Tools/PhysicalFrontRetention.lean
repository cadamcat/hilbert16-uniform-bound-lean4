import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveChronology
import Hilbert16.CleanRoom.PassivePair
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.RetainedAffine
/-! # Retaining the fresh thickness parameter through the lower list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace Shape

variable {m k m' k' a b c d : ℕ} {s : Shape m k} {s' : Shape m' k'}

/-- The extra ordinary coordinate precedes the retained ordinary
block and is fixed by every corresponding structural change. -/
theorem lifted.keeps_front (pair : s.lifted s') (left : s.fits a b)
    (right : s'.fits c d) (size : c = a+1) :
    s'.keeps (.ordinary 0) (.ordinary 0) := by
  cases s <;> cases s' <;> try exact False.elim pair
  all_goals simp only [fits] at left right
  all_goals try simp only [Shape.keeps,InputPlace.retained]
  all_goals try exact ⟨by omega, trivial⟩
  case affine.affine =>
    rename_i n b₁ c₁ L n' b₂ c₂ L'
    obtain ⟨σ,ord,rows⟩ := pair
    let j : Fin n' := ⟨0,by omega⟩
    have added : j ∉ range σ := by
      rintro ⟨i,hi⟩
      have eq := congrArg Fin.val hi
      rw [ord] at eq
      change _ = 0 at eq
      omega
    obtain ⟨eq,row⟩ := rows.2.2 _ added
    exact InputPlace.affine_row _ _ _ (u := j) (v := j) eq row
  case promotion.promotion =>
    rename_i n b₁ p n' b₂ p'
    obtain ⟨_,hk,used⟩ := pair
    have shift := Promotion.retains.shift (t := 1) used (by omega)
    refine ⟨by omega,?_,trivial⟩
    rw [← shift]
    cases InputPlace.residual p.residual <;> simp [InputPlace.shift] <;> omega

/-- The same first coordinate survives the entire corresponding
lower list on the one-coordinate enlarged chart. -/
theorem follows_lifted_front {xs : List (Shape m k)} {ys : List (Shape m' k')}
    (pair : List.Forall₂ Shape.lifted xs ys)
    (left : Follows Shape.fits xs a b) (right : Follows Shape.fits ys c d)
    (size : c = a+1) : Follows Shape.keeps ys (.ordinary 0) (.ordinary 0) := by
  induction pair generalizing a c with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨l,fit,tail⟩ := left
    obtain ⟨r,fit',tail'⟩ := right
    exact ⟨.ordinary 0,h.keeps_front fit fit' size,ih tail tail' (h.dimensions fit fit' size)⟩

end Shape

#print axioms Shape.lifted.keeps_front
#print axioms Shape.follows_lifted_front

end Hilbert16.CleanRoom
