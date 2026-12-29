import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.RetestableFields
/-!
# Terminal coefficient germs of the primitive library

An entry is the paired array at a specified flag substitution and a
specified ambient kernel derivative. Each retest must give the same
Taylor extraction as the source germ formula.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}

/-- The coefficient part of the primitive library.
Source: `04-calculus.tex:1107–1117`, `11-counting.tex:881–894`. -/
def PrimitiveTable (model : PrimitiveCertificate K) :=
  ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
    (C : RealFlagCoordinates F n b), PrimitiveFlagMap model C → List (Fin a) → PairedArray m n b

namespace PrimitiveTable

/-- All entries are realized in the common chart frame and the
coefficient germs of each re-evaluation are its prescribed extraction.
Source: `04-calculus.tex:90–158,1107–1117`, `11-counting.tex:881–894`. -/
def Valid (L : PrimitiveTable model) : Prop :=
  (∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
    (C : RealFlagCoordinates F n b) (A : PrimitiveFlagMap model C) (word : List (Fin a)),
      ChartFramed A word (L m n k F b C A word)) ∧
  ∀ (m n k m' n' k' : ℕ) (F : FlagSignature m k) (F' : FlagSignature m' k')
    (b : Space n) (b' : Space n') (C : RealFlagCoordinates F n b) (D : RealFlagCoordinates F' n' b')
    (A : PrimitiveFlagMap model C) (A' : PrimitiveFlagMap model D)
    (R : PrimitiveRetest A A') (word : List (Fin a)),
    ∃ (X : Type) (c c' : X) (T : TaylorRetest
      (c := ({context := c', dimension := n', point := b'} : Retest.OrdinaryChart X))
      (m' := m') (pairedArrayInChart c (L m n k F b C A word))),
      T.insertion = R.insertion ∧ T.ordinary.toFun = R.ordinary ∧
      (∀ sign j ν, ((T.increment sign j).coeff ν).germ =
        ((R.increment j).tree.array sign).coeff ν) ∧
      ∀ sign ν, (T.apply sign ν).germ = ((L m' n' k' F' b' D A' word) sign).coeff ν

end PrimitiveTable
end Hilbert16.CleanRoom
