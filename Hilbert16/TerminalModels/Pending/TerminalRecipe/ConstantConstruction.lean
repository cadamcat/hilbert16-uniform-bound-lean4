import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ConstantRealization
import Hilbert16.TerminalModels.Pending.TerminalRecipe.EmptyTuple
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
