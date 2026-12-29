import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.Blueprint.FlagCalculus.TrialResiduals
import Hilbert16.Blueprint.TestedSheets
/-!
# Comparing intrinsic sheets on an actual common tube

The full-tube derivative bound makes the actual square equation injective
in its unknown input. Two independently defined sheets in that same room
therefore have the same germ, with their original lifted equations retained.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {sign : Bool} {band : Fin m}

/-- A glued old equation can use different representatives near different
independent inputs. The retained lifted determination is common throughout
the tube; one pre-existing atlas chart need not cover the entire fiber.
Source: 04-calculus.tex:825–855,908–925. -/
structure LocallyLiftedTubeEquations (P : OrdinaryImplicitProblem Tag F n q b root)
    (sign : Bool) (band : Fin m) (E : ComplexTubeEquation (n + k) q) where
  lift : Tag
  represented : ∀ y x, (y, x) ∈ E.tube → ∀ i,
    ∃ r : RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩)
      lift (ordinaryGraphInput y x), E.equation (y, x) i = r.value

end Hilbert16.Blueprint
