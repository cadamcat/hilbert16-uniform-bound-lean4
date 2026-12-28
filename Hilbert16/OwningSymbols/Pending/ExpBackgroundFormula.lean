import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.LiftedConstants
/-!
# The background exponential is an independent local formula

Source: 04-calculus.tex:141–158,315–336.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Formula: `PacketFormula.exp (.atom (.background sign p l))`; at a point of a
representative `r` of the background take `W` its domain and `v` the atom value `r` (the
exponential is regular everywhere). Independence: `C.background_independent sign p l`, then
apply `Complex.exp` to the equal values. -/
/-- The exponential of a current background is a local packet formula, independent of the
free coordinates of the bands before its own. Source: 04-calculus.tex:141–158,315–336. -/
theorem expBackground_formula (C : PacketCore Tag F n b) (sign : Bool) (p l : Fin m) :
    (∃ f : PacketFormula C, LocalPacketFormula C (liftedExp (C.background sign p l)) f) ∧
      (liftedExp (C.background sign p l)).IndependentBefore (fun l => (F.freeNode l).val) p.val := by
  constructor
  · refine ⟨.exp (.atom (.background sign p l)), ⟨fun r x hx => ?_⟩⟩
    refine ⟨(C.background sign p l).domain r,
      fun _ => (C.background sign p l).value r,
      (C.background sign p l).domain_open r, hx, fun _ hy => hy, ?_, ?_, ?_⟩
    · intro a ha
      simp only [PacketFormula.atoms, List.mem_singleton] at ha
      subst ha
      exact ⟨r, rfl, fun _ hy => hy, fun _ _ => rfl⟩
    · intro _ _
      trivial
    · intro _ _
      rfl
  · intro r x y hx hy hord hfree
    exact congrArg Complex.exp
      (C.background_independent sign p l r x y hx hy hord hfree)

end Hilbert16.OwningSymbols
