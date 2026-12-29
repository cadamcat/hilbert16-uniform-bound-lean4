import Hilbert16.Blueprint.Elimination.Monomials.CurrentScaleChart
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.EliminationNumerics.Basic
import Hilbert16.EliminationNumerics.Blocks
import Hilbert16.EliminationNumerics.MonomialTools
/-!
# Actual triangular reevaluation under ordinary variation

The free scales stay fixed, and the dependent scales are uniquely determined
by their triangular equations. This identifies actual chart values with the
background reevaluation used in uniform flag comparisons.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k n : ℕ} {F : FlagSignature m k}

/-- Solve the triangular equations from the last node upwards, retaining
the original free scales. Source: `02-flags.tex:192–217`. -/
def reevaluatedScale (A : FlagSequence F) (q : ℕ) (b : Space m) (i : Fin m) : ℝ :=
  if i ∈ Set.range F.freeNode then A.scale q i else
    Real.exp ((∑ j, if h : i < j then
      F.coefficient i j * reevaluatedScale A q b j else 0) + b i)
termination_by m - i.val
decreasing_by omega

theorem reevaluatedScale_positive (A : FlagSequence F) (q : ℕ) (b : Space m) (i : Fin m) :
    0 < reevaluatedScale A q b i := by
  rw [reevaluatedScale]
  split_ifs
  · exact A.positive q i
  · exact Real.exp_pos _

theorem reevaluatedScale_free (A : FlagSequence F) (q : ℕ) (b : Space m)
    (i : Fin m) (hi : i ∈ Set.range F.freeNode) :
    reevaluatedScale A q b i = A.scale q i := by
  rw [reevaluatedScale, if_pos hi]

theorem reevaluatedScale_dependent (A : FlagSequence F) (q : ℕ) (b : Space m)
    (i : Fin m) (hi : i ∉ Set.range F.freeNode) :
    Real.log (reevaluatedScale A q b i) =
      ∑ j, F.coefficient i j * reevaluatedScale A q b j + b i := by
  rw [reevaluatedScale, if_neg hi, Real.log_exp]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j
  · simp only [dif_pos hij]
  · simp only [dif_neg hij, F.triangular i j (not_lt.mp hij), zero_mul]

/-- Positive solutions with the same free values and backgrounds agree.
Source: `02-flags.tex:33–49,192–217`. -/
theorem triangular_scale_unique (z z' b : Space m)
    (hz : ∀ i, 0 < z i) (hz' : ∀ i, 0 < z' i)
    (hfree : ∀ i, i ∈ Set.range F.freeNode → z i = z' i)
    (hdep : ∀ i, i ∉ Set.range F.freeNode →
      Real.log (z i) = ∑ j, F.coefficient i j * z j + b i)
    (hdep' : ∀ i, i ∉ Set.range F.freeNode →
      Real.log (z' i) = ∑ j, F.coefficient i j * z' j + b i) : z = z' := by
  funext first
  apply EliminationNumerics.downward_induction first (fun i => z i = z' i) _ first le_rfl
  intro i _ hih
  by_cases hi : i ∈ Set.range F.freeNode
  · exact hfree i hi
  · have hlog : Real.log (z i) = Real.log (z' i) := by
      rw [hdep i hi, hdep' i hi]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i < j
      · rw [hih j hij]
      · simp only [F.triangular i j (not_lt.mp hij), zero_mul]
    have h := congrArg Real.exp hlog
    simpa only [Real.exp_log (hz i), Real.exp_log (hz' i)] using h

end Hilbert16.EliminationCharts
