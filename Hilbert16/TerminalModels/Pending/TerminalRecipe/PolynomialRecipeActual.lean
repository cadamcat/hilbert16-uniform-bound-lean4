import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.Systems
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
/-! # The actual value identity of a retained polynomial recipe -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Rewrite `Q.actual` backwards using
`Q.core.realFunction_identity`, then use `R.realization.actual.real_identity`.
Each operand lies in its tuple core's room by the operation's `input_room`.
Transport that core by `R.input_core` and use the stored real field's `actual`.
Source: `04-calculus.tex:245–313,1089–1105`; `11-counting.tex:872–894`. -/

/-- Transport one real central value along an equality of packet cores.
The membership proof is the same point, cast to the target core's room. -/
private theorem core_realCentral_value_eq {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n}
    {C₁ C₂ : PacketCore Tag F n b} (hC : C₁ = C₂) {x : Space (n + k)}
    (hx : x ∈ C₁.realDomain) :
    (C₁.realCentral x hx).value =
      (C₂.realCentral x
        (cast (congrArg (fun C => x ∈ C.realDomain) hC) hx)).value := by
  cases hC
  rfl

/-- The same stored scalar has the actual polynomial of the same stored operands. -/
theorem RealPolynomialRecipe.actual_value {Tag : Type} {m n k s : ℕ}
    {F : FlagSignature m k} {b : Space n} {C Q : RealPacketField Tag F n b}
    {Y : Fin s → RealPacketField Tag F n b} {p : PacketPolynomial s}
    (R : RealPolynomialRecipe C Y p Q) :
    ∀ x ∈ Q.core.realDomain, (Q.value x : ℂ) = p.eval (fun j => ((Y j).value x : ℂ)) := by
  intro x hx
  -- `Q.actual` is the stored form of `realFunction_identity`: the real value
  -- equals the output central representative. The operation identity then
  -- evaluates that representative on the input rooms.
  rw [← Q.actual x hx, R.realization.actual.real_identity x hx]
  refine congrArg p.eval (funext fun j => ?_)
  have hC : R.tuple.core j = (Y j).core := R.input_core j
  have hxj : x ∈ (R.tuple.core j).realDomain :=
    R.realization.actual.input_room j hx
  rw [core_realCentral_value_eq hC hxj]
  exact (Y j).actual x (cast (congrArg (fun C => x ∈ C.realDomain) hC) hxj)

end Hilbert16.TerminalModels.TerminalRecipe
