import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.BoxKernels.AdditiveKernel.Room
/-!
# Choosing an inner damped additive room

The bounded caps are halved and the clock threshold is increased after
the outer room is fixed. The original action-ratio guard is retained.
Source: 06-additive.tex:129–170; 10-terminal.tex:973–991.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.TerminalModels.OuterDomains

open Hilbert16.Blueprint Hilbert16.BoxKernels Hilbert16.TerminalAnnuli

/- Copy S. Set the threshold to outer.thr + 1 and halve amp and pSlack.
The amplitude budget follows by transitivity through outer.amp_le;
positivity, threshold, smallness and strict gaps use the outer fields.
This is only a numerical room choice, not a closure claim at Q = 4q. -/
/-- Choose stricter damped additive caps without changing the spec.
Source: 06-additive.tex:129–170; 10-terminal.tex:973–991. -/
theorem exists_additive_innerRoom {S : AdditiveASpec} (outer : AddRoom S) :
    ∃ inner : AddRoom S,
      inner.thr = outer.thr + 1 ∧
      inner.amp = outer.amp / 2 ∧
      inner.pSlack = outer.pSlack / 2 ∧
      outer.thr < inner.thr ∧
      inner.amp < outer.amp ∧
      inner.pSlack < outer.pSlack := by
  refine ⟨⟨outer.thr + 1, outer.amp / 2, outer.pSlack / 2,
    by linarith [outer.thr_large],
    by linarith [outer.amp_pos],
    by
      have hhalf : outer.amp / 2 ≤ outer.amp := by linarith [outer.amp_pos]
      exact hhalf.trans outer.amp_le,
    by linarith [outer.pSlack_pos],
    by linarith [outer.pSlack_pos, outer.pSlack_small]⟩,
    rfl, rfl, rfl,
    by linarith,
    by linarith [outer.amp_pos],
    by linarith [outer.pSlack_pos]⟩

end Hilbert16.TerminalModels.OuterDomains
