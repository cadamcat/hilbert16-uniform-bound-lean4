import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
/-! # A finite count of literal source coefficients in the original request -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

open Classical in
/-- Sum the actual expansion lengths over the finite listed and used labels
and the derivative words. Only nonterminal labels can be requested raw sources.
Repeated source terms remain separate positions in each expansion.
Source: 04-calculus.tex:95–109,356–367,407–452. -/
def displayedSourceExpansionCount {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (gamma : Space m)
    (Q : PacketRequest m n k b) : ℕ :=
  ((displayedFactorKeys Q.labels Q.domainUses).map fun p =>
    if h : p.2.1.val < m then
      (Q.derivatives.toList.map fun word =>
        (formulaSourceExpansion
          (sourceDisplayedFormula C gamma p.1 ⟨p.2.1.val, h⟩ p.2.2) word).length).sum
    else 0).sum

end Hilbert16.ExponentialMonomial
