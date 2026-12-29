import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
/-!
# Finite simultaneous owning truncations

Every old equation has its own raw child support and cutoff. Only the
finite union of their strictly positive retained exponents is placed on
a common coefficient room.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- The finite raw child lists are selected separately for each equation.
Negative raw children are retained here; cleanup deletes their transition
contributions without changing these supports.
Source: 04-calculus.tex:494–537,1006–1048. -/
structure FiniteOwningTruncations (P : OrdinaryImplicitProblem Tag F n q b root)
    (sign : Bool) (band : Fin m) (budget : ℝ) where
  truncation : ∀ i, PrefixTruncation (P.equation i).tree sign band 0 budget

namespace FiniteOwningTruncations

variable {sign : Bool} {band : Fin m} {budget : ℝ}

/-- The selected positive seed list is the finite union of the actual raw
child truncations, with zero separated as the outer equation. -/
def terms (T : FiniteOwningTruncations P sign band budget) : Finset ℝ :=
  (Finset.univ.biUnion (fun i => (T.truncation i).terms)).filter (0 < ·)

end FiniteOwningTruncations

end Hilbert16.Blueprint
