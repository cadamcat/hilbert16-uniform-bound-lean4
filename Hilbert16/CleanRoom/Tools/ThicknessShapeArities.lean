import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalCounts
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.Tools.PendingLiftedShapes
/-! # The additional ordinary input at every lifted boundary

The literal chronology places the new thickness and its rotation
before the paired lower structural operations. The two actual
arity traces show that all paired changes retain exactly one
additional outer independent variable.
Source: `05-elimination.tex:233–269,653–673,870–909,970–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k m' k' a b c d : ℕ}
  {x : Shape m k} {y : Shape m' k'}

/-- The recorded arity of a shape is its actual source arity. -/
theorem Shape.fits.input_arity (h : x.fits a b) : x.inputArity = a := by
  cases x <;> simp only [Shape.fits,Shape.inputArity] at h ⊢ <;> omega

/-- Two paired structural changes have equal changes of ordinary
arity. In particular a difference of one input is preserved. -/
theorem Shape.lifted.successor_arity (paired : x.lifted y) (old : x.fits a b) (new : y.fits c d)
    (start : c = a+1) : d=b+1 := by
  cases x <;> cases y <;> try exact False.elim paired
  all_goals simp only [Shape.fits] at old new
  all_goals omega

/-- The actual arity traces refine each pair in the structural
list to the one-parameter thickness relation. -/
theorem Shape.paired_arity {xs : List (Shape m k)} {ys : List (Shape m' k')}
    (paired : List.Forall₂ Shape.lifted xs ys)
    (old : Follows Shape.fits xs a b) (new : Follows Shape.fits ys c d)
    (start : c=a+1) : List.Forall₂ Shape.thicknessLifted xs ys ∧ d=b+1 := by
  induction paired generalizing a c with
  | nil =>
    change a=b at old
    change c=d at new
    exact ⟨List.Forall₂.nil,by omega⟩
  | cons pair pairs ih =>
    obtain ⟨u,prev,tail⟩ := old
    obtain ⟨v,next,tail'⟩ := new
    have same := pair.successor_arity prev next start
    obtain ⟨rest,endEq⟩ := ih tail tail' same
    have arity := next.input_arity.trans (start.trans (congrArg (·+1) prev.input_arity.symm))
    exact ⟨List.Forall₂.cons ⟨pair,arity⟩ rest,endEq⟩

#print axioms Shape.paired_arity

end Hilbert16.CleanRoom
