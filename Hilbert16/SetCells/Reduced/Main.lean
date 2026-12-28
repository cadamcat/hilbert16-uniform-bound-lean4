import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.OMinimal.Statements
import Hilbert16.SetCells.Reduced.AStep
import Hilbert16.SetCells.Reduced.AddStep
import Hilbert16.SetCells.Reduced.Algebra
import Hilbert16.SetCells.Reduced.Claims
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Level
import Hilbert16.SetCells.Reduced.Writing
/-!
# Reduced functions in every dimension

The induction of Lion and Rolin on the dimension: analytic functions of
bounded reduced functions are reduced (claim `A`), and reduced functions form
an algebra closed under inverses, rational powers and gluing (claim `B`).
Consequently every globally subanalytic set is defined by signs of reduced
functions, which gives o-minimality of the line and generic analyticity.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

theorem reducedAlgebra_zero : ReducedAlgebra (R 0) where
  const := fun _ => trivial
  coord := fun _ => trivial
  add := fun _ _ _ _ => trivial
  mul := fun _ _ _ _ => trivial
  inv := fun _ _ _ => trivial
  rpow := fun _ _ _ _ => trivial
  glue := fun _ _ _ _ _ _ _ _ => trivial

theorem aClaim_zero : AClaim 0 := fun _ _ _ _ _ _ _ _ _ => trivial

/-- Claim `A` one dimension higher: Propositions 1 and 2 of Lion–Rolin and the
reduction of `A_{n+1}` to Proposition 1.
Source: refs/lion-rolin-1997-aif-1583.txt:466–790 (§§1.3–1.7). -/
theorem aClaim_succ {n : ℕ} (hA : AClaim n) (hB : ReducedAlgebra (R n)) : AClaim (n + 1) :=
  aClaim_succ_of hA hB

/-- Sums of reduced functions one dimension higher, by dominance regions and
claim `A` for `(u, v) ↦ u + v`. Source: refs/lion-rolin-1997-aif-1583.txt:445–465 (§1.2). -/
theorem R_succ_add {n : ℕ} (hA' : AClaim (n + 1)) (hB : ReducedAlgebra (R n))
    {f g : Space (n + 1) → ℝ} (hf : R (n + 1) f) (hg : R (n + 1) g) :
    R (n + 1) (fun z => f z + g z) :=
  R_succ_add_of_aClaim hB hA' hf hg

theorem reducedAlgebra_succ {n : ℕ} (hA' : AClaim (n + 1)) (hB : ReducedAlgebra (R n)) :
    ReducedAlgebra (R (n + 1)) where
  const := R_succ_const hB
  coord := R_succ_coord hB
  add := fun _ _ hf hg => R_succ_add hA' hB hf hg
  mul := fun _ _ hf hg => R_succ_mul hB hf hg
  inv := fun _ hf hne => R_succ_inv hB hf hne
  rpow := fun _ hf hpos q => R_succ_rpow hB hf hpos q
  glue := fun _ _ _ hS hg hcov _ hf => R_succ_glue hB hS hg hcov hf

/-- The induction on the dimension. Source: refs/lion-rolin-1997-aif-1583.txt:466–480 (§1.0). -/
theorem reduced_all : ∀ n, AClaim n ∧ ReducedAlgebra (R n)
  | 0 => ⟨aClaim_zero, reducedAlgebra_zero⟩
  | n + 1 =>
      have ih := reduced_all n
      have hA' := aClaim_succ ih.1 ih.2
      ⟨hA', reducedAlgebra_succ hA' ih.2⟩

end Hilbert16.SetCells.Reduced
