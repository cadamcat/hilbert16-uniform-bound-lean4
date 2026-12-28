import Mathlib.Topology.Compactness.Compact
import Hilbert16.AnalyticOperations.LiftedComposition
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.BackgroundStability
import Hilbert16.Retest.CoefficientFiber
/-! # Actual triangular reevaluation at fixed free scales -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- Reevaluate the triangular relations from the last node upwards, with
the given free coordinates and the current background values. -/
def triangularScale (F : FlagSignature m k) (u : Space k) (β : Space m)
    (i : Fin m) : ℝ :=
  if h : ∃ l, F.freeNode l = i then u (Classical.choose h)
  else Real.exp ((∑ j : Fin m, if _hij : i < j then
    F.coefficient i j * triangularScale F u β j else 0) + β i)
termination_by m - i.val
decreasing_by omega

/-- The free inputs are retained literally. -/
theorem triangularScale_free (u : Space k) (β : Space m) (l : Fin k) :
    triangularScale F u β (F.freeNode l) = u l := by
  rw [triangularScale]
  have h : ∃ r, F.freeNode r = F.freeNode l := ⟨l, rfl⟩
  rw [dite_eq_left h]
  exact congrArg u (F.freeNode.injective (Classical.choose_spec h))

/-- Each dependent node satisfies the full, untruncated coefficient sum. -/
theorem triangularScale_dependent (u : Space k) (β : Space m) (i : Fin m)
    (hi : i ∉ Set.range F.freeNode) :
    triangularScale F u β i = Real.exp
      ((∑ j, F.coefficient i j * triangularScale F u β j) + β i) := by
  have hi' : ¬ ∃ l, F.freeNode l = i := hi
  rw [triangularScale, dite_eq_right hi']
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j
  · simp only [dite_eq_left hij]
  · simp only [dite_eq_right hij, F.triangular i j (le_of_not_gt hij), zero_mul]

/-- Positive free inputs give positive scales at every node. -/
theorem triangularScale_positive (u : Space k) (β : Space m)
    (hu : ∀ l, 0 < u l) (i : Fin m) : 0 < triangularScale F u β i := by
  by_cases hi : i ∈ Set.range F.freeNode
  · obtain ⟨l, rfl⟩ := hi
    rw [triangularScale_free]
    exact hu l
  · rw [triangularScale_dependent u β i hi]
    exact Real.exp_pos _

/-- Triangularity makes the current scales unique once free values and
backgrounds are fixed. -/
theorem triangularScale_unique (u : Space k) (β v : Space m)
    (hfree : ∀ l, v (F.freeNode l) = u l)
    (hdep : ∀ i, i ∉ Set.range F.freeNode →
      v i = Real.exp ((∑ j, F.coefficient i j * v j) + β i)) :
    v = triangularScale F u β := by
  have aux : ∀ r : ℕ, ∀ i : Fin m, m - i.val = r →
      v i = triangularScale F u β i := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro i hir
      by_cases hi : i ∈ Set.range F.freeNode
      · obtain ⟨l, rfl⟩ := hi
        exact (hfree l).trans (triangularScale_free u β l).symm
      · rw [hdep i hi, triangularScale_dependent u β i hi]
        congr 2
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i < j
        · rw [ih (m - j.val) (by have hj := j.isLt; omega) j rfl]
        · rw [F.triangular i j (le_of_not_gt hij), zero_mul, zero_mul]
  funext i
  exact aux (m - i.val) i rfl

/-- The exact background variation required by the stability theorem. -/
def packetBackgroundVariation (A : FlagSequence F) : RealBackgroundVariation A where
  scale q β := triangularScale F (fun l => A.scale q (F.freeNode l)) β
  positive q β := triangularScale_positive _ β (fun l => A.positive q (F.freeNode l))
  free_fixed q β := triangularScale_free _ β
  dependent q β i hi := by
    rw [triangularScale_dependent _ β i hi, Real.log_exp]

/-- At the original backgrounds this construction recovers every original
scale, including dependent nodes. -/
theorem packetBackgroundVariation_original (A : FlagSequence F) (q : ℕ) :
    (packetBackgroundVariation A).scale q (A.background q) = A.scale q := by
  symm
  apply triangularScale_unique
  · intro l
    rfl
  · intro i hi
    rw [← A.exact_dependency q i hi, Real.exp_log (A.positive q i)]

end Hilbert16.AnalyticOperations
