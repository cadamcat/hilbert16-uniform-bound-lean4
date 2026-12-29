import Hilbert16.Blueprint.Elimination.CommonDomains.RootTube
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Mathlib.Analysis.Normed.Operator.Prod
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.GraphInsert
/-! # Implicit root bounds from eventual hypotheses

The quantitative inverse needs its hypotheses at every index. Hypotheses
that hold from some index on are completed by the trivial equation `v = 0`
with the zero at the origin before that index. The exponents are still
those fixed by the powers alone.
Source: `05-elimination.tex:184–218,419–428`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics

section Center

variable {n p w : ℕ}

/-- The partial derivative in the unknown block. -/
theorem fderiv_append_right {E : Space (n + w) → Space p} {x : Space n} {v : Space w}
    (h : DifferentiableAt ℝ E (Fin.append x v)) :
    fderiv ℝ (fun u => E (Fin.append x u)) v = fderiv ℝ E (Fin.append x v) ∘L unkIncl n w := by
  have inner : HasFDerivAt (fun u : Space w => srcIncl n w x + unkIncl n w u) (unkIncl n w) v :=
    (unkIncl n w).hasFDerivAt.const_add _
  have e : (fun u => E (Fin.append x u)) = E ∘ fun u => srcIncl n w x + unkIncl n w u := by
    funext u
    simp only [Function.comp_apply, ← append_eq_add]
  have hv : srcIncl n w x + unkIncl n w v = Fin.append x v := (append_eq_add x v).symm
  rw [e]
  rw [← hv] at h
  have := (h.hasFDerivAt.comp v inner).fderiv
  rw [hv] at this
  exact this

end Center

section Data

variable {n p w : ℕ}

end Data

end Hilbert16.CleanRoom
