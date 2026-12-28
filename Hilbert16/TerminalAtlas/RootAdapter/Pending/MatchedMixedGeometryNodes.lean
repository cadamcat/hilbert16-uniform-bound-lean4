import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.OneRateLayers.Pending.RetestPrimaryClock
import Hilbert16.OneRateLayers.Pending.RetestScaleRow
import Hilbert16.Retest.FlagInsertion
/-! # The retained nodes of an unbalanced mixed chart

The primary clocks retain their rows. The two leading logarithm
rows then determine the ratio row, and its first positive coordinate
determines the retirement node. The same three cuts are retained.
Source: `05-elimination.tex:100–182`, `08-mixed.tex:105–127,1166–1183,1395–1408`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k M N L : ℕ} {F : FlagSignature m k} {F' : FlagSignature M L}
  {b : Space n} {b' : Space N} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' N b'}

private theorem first_positive_retained (node : Fin m ↪o Fin M)
    (old : Space m) (new : Space M) (i : Fin m) (j : Fin M)
    (kept : ∀ l, new (node l) = old l) (fresh : ∀ l ∉ range node, new l = 0)
    (oldPos : 0 < old i) (oldBefore : ∀ l < i, old l = 0)
    (newPos : 0 < new j) (newBefore : ∀ l < j, new l = 0) : j = node i := by
  apply le_antisymm
  · by_contra! h
    have zero := newBefore (node i) h
    rw [kept] at zero
    exact oldPos.ne' zero
  · by_contra! h
    by_cases inRange : j ∈ range node
    · obtain ⟨l, rfl⟩ := inRange
      have before : l < i := lt_of_not_ge fun nlt => (not_lt_of_ge (node.monotone nlt)) h
      have zero := oldBefore l before
      rw [← kept l] at zero
      exact newPos.ne' zero
    · exact newPos.ne' (fresh j inRange)

private theorem dependent_rows_distinct (f : FlagSequence F') {i j : Fin M}
    (before : i < j) (left : i ∉ range F'.freeNode) (right : j ∉ range F'.freeNode) :
    F'.coefficient i ≠ F'.coefficient j := by
  intro rowEq
  have atPoint (q : ℕ) : f.scale q j / f.scale q i = Real.exp (f.background q j - f.background q i) := by
    calc
      _ = Real.exp (Real.log (f.scale q j) - Real.log (f.scale q i)) := by
        rw [Real.exp_sub, Real.exp_log (f.positive q j), Real.exp_log (f.positive q i)]
      _ = _ := by
        rw [f.exact_dependency q j right, f.exact_dependency q i left, rowEq]
        congr 1
        ring
  have coordinate (r : Fin M) : Tendsto (fun q => f.background q r) atTop (𝓝 (f.backgroundLimit r)) :=
    (continuous_apply r).continuousAt.tendsto.comp f.background_converges
  have limit : Tendsto (fun q => Real.exp (f.background q j - f.background q i)) atTop
      (𝓝 (Real.exp (f.backgroundLimit j - f.backgroundLimit i))) :=
    Real.continuous_exp.continuousAt.tendsto.comp ((coordinate j).sub (coordinate i))
  have ratio : Tendsto (fun q => f.scale q j / f.scale q i) atTop
      (𝓝 (Real.exp (f.backgroundLimit j - f.backgroundLimit i))) :=
    limit.congr (fun q => (atPoint q).symm)
  exact (Real.exp_pos _).ne' (tendsto_nhds_unique ratio (f.hierarchy i j before))

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {A : PrimitiveFlagMap (.mixed S C) D} {A' : PrimitiveFlagMap (.mixed S C) D'}

/-- The actual mixed-clock, ratio and retirement cuts move by the same
node embedding as the retained flag. The ratio row comes from the two
retained leading logarithm rows. -/
theorem retest_unbalanced_geometry_nodes (R : PrimitiveRetest A A') (d : Fin 2)
    (old : MixedUnbalancedGeometry A d) (new : MixedUnbalancedGeometry A' d)
    (dependent : ∀ i, i ∉ range F.freeNode → R.oldNode i ∉ range F'.freeNode) :
    (∀ c, new.leadingNode c = R.oldNode (old.leadingNode c)) ∧
    new.ratioNode = R.oldNode old.ratioNode ∧
    new.retirementNode = R.oldNode old.retirementNode := by
  have leading c : new.leadingNode c = R.oldNode (old.leadingNode c) := by
    let oldRow := (A.primary (old.primaryIndex c)).coefficient
    let newRow := (A'.primary (new.primaryIndex c)).coefficient
    have eq := (retest_primary_clock R c (old.primary_eq c) (new.primary_eq c)).1
    have retained (l : Fin m) : newRow (R.oldNode l) = oldRow l :=
      (congrFun eq _).trans (R.exponent_coordinates oldRow l)
    have added (l : Fin M) (fresh : l ∉ range R.oldNode) : newRow l = 0 :=
      (congrFun eq _).trans (R.exponent_zero_elsewhere oldRow l fresh)
    exact first_positive_retained R.oldNode oldRow newRow _ _ retained added
      (old.leading_pos c) (old.leading_before c) (new.leading_pos c) (new.leading_before c)
  have row (i : Fin m) (dep : i ∉ range F.freeNode) :=
    (retest_scale_row R.toRetestCoordinates i dep (dependent i dep)).1
  have ratioRow : F'.coefficient new.ratioNode = F'.coefficient (R.oldNode old.ratioNode) := by
    funext j
    have fine := congrFun new.log_row_tie j
    rw [leading d, leading (otherMixedClock d)] at fine
    by_cases kept : j ∈ range R.oldNode
    · obtain ⟨i, rfl⟩ := kept
      have oldEq := congrFun old.log_row_tie i
      simp only [Pi.add_apply] at fine oldEq
      rw [row _ (old.leading_dependent d), R.exponent_coordinates,
        row _ (old.leading_dependent (otherMixedClock d)), R.exponent_coordinates] at fine
      rw [row _ old.ratio_dependent, R.exponent_coordinates]
      linarith
    · simp only [Pi.add_apply] at fine
      rw [row _ (old.leading_dependent d), R.exponent_zero_elsewhere _ _ kept,
        row _ (old.leading_dependent (otherMixedClock d)), R.exponent_zero_elsewhere _ _ kept] at fine
      rw [row _ old.ratio_dependent, R.exponent_zero_elsewhere _ _ kept]
      linarith
  have ratio : new.ratioNode = R.oldNode old.ratioNode := by
    by_contra different
    rcases lt_or_gt_of_ne different with before | after
    · exact dependent_rows_distinct D'.flag before new.ratio_dependent (dependent _ old.ratio_dependent) ratioRow
    · exact dependent_rows_distinct D'.flag after (dependent _ old.ratio_dependent) new.ratio_dependent ratioRow.symm
  have newRow := ratioRow.trans (row old.ratioNode old.ratio_dependent)
  exact ⟨leading, ratio, first_positive_retained R.oldNode (F.coefficient old.ratioNode)
    (F'.coefficient new.ratioNode) _ _
    (fun l => (congrFun newRow _).trans (R.exponent_coordinates _ l))
    (fun l outside => (congrFun newRow _).trans (R.exponent_zero_elsewhere _ l outside))
    old.retirement_pos old.retirement_before new.retirement_pos new.retirement_before⟩

#print axioms retest_unbalanced_geometry_nodes

end Hilbert16.MixedLayers
