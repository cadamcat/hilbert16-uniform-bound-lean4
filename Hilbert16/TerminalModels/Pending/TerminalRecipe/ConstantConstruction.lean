import Hilbert16.TerminalModels.Pending.TerminalRecipe.ConstantRealization
/-! # A constant source field with its retained finite recipe -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Retain a literal constant's own data as the output of its empty finite
polynomial recipe. Source: `04-calculus.tex:245–313`; `11-counting.tex:838–879`. -/
def literalConstantRecipe {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b) (c : ℝ)
    (actual : ∀ r x, x ∈ P.core.central.domain r → P.core.central.value r x = (c : ℂ))
    (formal : ∀ sign, (P.core.tree.array sign).toHahnSeries =
      (PacketPolynomial.constant (c : ℂ) : PacketPolynomial 0).series
        (Fin.elim0 : Fin 0 → Retest.CoefficientArray m (ComplexOrdinaryGerm b))) :
    RealPolynomialRecipe P (Fin.elim0 : Fin 0 → RealPacketField Tag F n b)
      (PacketPolynomial.constant (c : ℂ)) P where
  tuple := emptyPacketTuple P.core
  input_core := fun j => Fin.elim0 j
  input_data := fun j => Fin.elim0 j
  realization := (constantPolynomialRealization P c actual formal).some

end Hilbert16.TerminalModels.TerminalRecipe
