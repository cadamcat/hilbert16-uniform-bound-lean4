import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Source formulas of the actual triangular scales and Taylor raws -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Resolve a bounded number of steps of the strict upper triangular scale
relations. Free nodes are the actual independent coordinates. Every dependent
node is the exponential of its later scales and original background atom.
Source: 02-flags.tex:33–49; 04-calculus.tex:315–336,407–452. -/
def triangularSourceScaleFormula (C : PacketCore Tag F n b) (sign : Bool) (band : Fin m) :
    ℕ → Fin m → PacketFormula C
  | 0, _ => .constant 0
  | depth + 1, l =>
      if h : l ∈ Set.range F.freeNode then
        .coordinate (Fin.natAdd n (Classical.choose h))
      else
        .exp (.add
          (PacketFormula.sum ((List.finRange m).filterMap fun q =>
            if l < q then
              some (.mul (.constant (F.coefficient l q : ℂ))
                (triangularSourceScaleFormula C sign band depth q))
            else none))
          (.atom (.background sign band l)))

/-- The finite triangular stack has at most m nodes, so m steps retain the
entire actual scale formula without introducing logarithm source atoms.
Source: 02-flags.tex:33–49; 04-calculus.tex:315–336,407–452. -/
def sourceScaleFormula (C : PacketCore Tag F n b) (sign : Bool) (band l : Fin m) :
    PacketFormula C := triangularSourceScaleFormula C sign band m l

/-- The retained tail monomial reads only rates at or after the actual band.
Source: 04-calculus.tex:315–354,407–452. -/
def sourceBandMonomialFormula (C : PacketCore Tag F n b) (sign : Bool)
    (band : Fin m) (mu : Space m) : PacketFormula C :=
  .exp (PacketFormula.sum (((List.finRange m).filter fun l => decide (band ≤ l)).map
    fun l => .mul (.constant (-(mu l : ℂ))) (sourceScaleFormula C sign band l)))

/-- Retain each original Taylor factor and background power, together with
its exact later-rate monomial and scalar coefficient.
Source: 04-calculus.tex:315–354,407–452. -/
def sourceTaylorTermFormula (C : PacketCore Tag F n b) (sign : Bool) (band : Fin m)
    (tau : TaylorTerm m band.val) : PacketFormula C :=
  .mul
    (.mul
      (.mul (.constant tau.coeff)
        ((tau.factors.map fun f =>
          PacketFormula.atom (.backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩)).foldr
            PacketFormula.mul (.constant 1)))
      (.exp (PacketFormula.sum (List.ofFn fun l : Fin m =>
        PacketFormula.mul (.constant (tau.background l : ℂ)) (.atom (.background sign band l))))))
    (sourceBandMonomialFormula C sign band tau.rate)

/-- The original finite list and its order are retained before any room,
family member, point or source estimate is chosen.
Source: 04-calculus.tex:315–354,407–452. -/
def sourceTaylorSeriesFormula (C : PacketCore Tag F n b) (sign : Bool) (band : Fin m)
    (terms : List (TaylorTerm m band.val)) : PacketFormula C :=
  PacketFormula.sum (terms.map (sourceTaylorTermFormula C sign band))

/-- The displayed label keeps its actual displayedTerms list. Root/on-path
monomials are factor-free lists; the off-path case is the original Taylor raw.
Source: 04-calculus.tex:315–354,407–452. -/
def sourceDisplayedFormula (C : PacketCore Tag F n b) (gamma : Space m) (sign : Bool)
    (band : Fin m) (alpha : Space band.val) : PacketFormula C :=
  sourceTaylorSeriesFormula C sign band (displayedTerms C gamma sign band alpha)

end Hilbert16.ExponentialMonomial
