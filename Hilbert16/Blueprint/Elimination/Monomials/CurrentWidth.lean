import Hilbert16.Blueprint.Elimination.Monomials.BoundedBackgroundJets
import Hilbert16.Blueprint.Elimination.Monomials.CurrentScaleChart
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `CurrentWidth`

One declaration of `Hilbert16.Blueprint.Elimination.Monomials`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

variable {m k n : ℕ} {F : FlagSignature m k}

/-- A strict positive-order width with its retained bounded log remainder.
Keeping that remainder is essential when it supplies the new ordinary degree
of freedom. Source: `05-elimination.tex:103–115,414–415`. -/
structure CurrentWidth (C : CurrentScaleChart F n) where
  exponent : Space m
  first : Fin m
  first_positive : 0 < exponent first
  before_first : ∀ i, i < first → exponent i = 0
  logRemainder : ℕ → Space (n + k) → Space 1
  remainder_jets : BoundedBackgroundJets logRemainder C.domain
