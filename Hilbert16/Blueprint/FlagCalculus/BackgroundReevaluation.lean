import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
/-! # Reevaluating the actual triangular flag relations -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Keep every independent free scale and reevaluate the triangular
relations with the specified actual backgrounds.
Source: 02-flags.tex:192–217. -/
def reevaluatedFlagScale {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (q : ℕ) (background : Space m) (i : Fin m) : ℝ := by
  classical
  exact if i ∈ Set.range F.freeNode then A.scale q i else
    Real.exp ((∑ j : Fin m, if h : i < j then
      F.coefficient i j * reevaluatedFlagScale A q background j else 0) + background i)
termination_by m - i.val
decreasing_by omega

theorem reevaluatedFlagScale_positive {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (q : ℕ) (background : Space m) (i : Fin m) :
    0 < reevaluatedFlagScale A q background i := by
  rw [reevaluatedFlagScale]
  split
  · exact A.positive q i
  · exact Real.exp_pos _

/-- The finite recursion produces the WHOLE bounded-background variation
record, with no variation output or changed scale as an input. -/
def FlagSequence.backgroundVariation {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) : RealBackgroundVariation A where
  scale := reevaluatedFlagScale A
  positive := reevaluatedFlagScale_positive A
  free_fixed := by
    intro q background l
    rw [reevaluatedFlagScale]
    simp only [if_pos (show F.freeNode l ∈ Set.range F.freeNode from ⟨l, rfl⟩)]
  dependent := by
    classical
    intro q background i hi
    rw [reevaluatedFlagScale, if_neg hi, Real.log_exp]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : i < j
    · simp only [dif_pos hij]
    · simp only [dif_neg hij, F.triangular i j (le_of_not_gt hij), zero_mul]

/-- Positive solutions of the same triangular relations and same free
coordinates are unique, pointwise on the entire background space. -/
theorem RealBackgroundVariation.unique_scales {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} (V : RealBackgroundVariation A) (q : ℕ) (background : Space m)
    (s : Space m) (positive : ∀ i, 0 < s i)
    (free : ∀ l, s (F.freeNode l) = A.scale q (F.freeNode l))
    (dependent : ∀ i, i ∉ Set.range F.freeNode →
      Real.log (s i) = ∑ j, F.coefficient i j * s j + background i) :
    s = V.scale q background := by
  classical
  have aux : ∀ r : ℕ, ∀ i : Fin m, m - i.val = r → s i = V.scale q background i := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro i hir
      by_cases hi : i ∈ Set.range F.freeNode
      · obtain ⟨l, rfl⟩ := hi
        exact (free l).trans (V.free_fixed q background l).symm
      · have heq : Real.log (s i) = Real.log (V.scale q background i) := by
          rw [dependent i hi, V.dependent q background i hi]
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          by_cases hij : i < j
          · rw [ih (m - j.val) (by have h := j.isLt; omega) j rfl]
          · rw [F.triangular i j (le_of_not_gt hij), zero_mul, zero_mul]
        exact (Real.exp_log (positive i)).symm.trans
          ((congrArg Real.exp heq).trans (Real.exp_log (V.positive q background i)))
  funext i
  exact aux (m - i.val) i rfl

#print axioms reevaluatedFlagScale_positive
#print axioms FlagSequence.backgroundVariation
#print axioms RealBackgroundVariation.unique_scales

end Hilbert16.Blueprint
