import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.OneRateLayers.Pending.RetestPrimaryClock
import Hilbert16.OneRateLayers.Pending.RetestScaleRow
import Hilbert16.Retest.FlagInsertion
/-! # Vanishing rows at an unused coordinate of a mixed retest

Every node in the support of a primary clock is dependent. A supported
node of the new clock comes from the same supported node of the old
clock. The retained dependent logarithms then have zero coefficient
at each unused coordinate, including the retained ratio logarithm.
Source: `05-elimination.tex:100–182`, `08-mixed.tex:105–127,1395–1408`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k M N L a : ℕ} {F : FlagSignature m k} {F' : FlagSignature M L}
  {b : Space n} {b' : Space N} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' N b'}
  {S : MixedSpec} {K : ScalarKernel a} {C : MixedCertificate K S}
  {A : PrimitiveFlagMap (.mixed S C) D} {A' : PrimitiveFlagMap (.mixed S C) D'}
  {d : Fin 2}

/-- The actual fast and small presentation rows vanish at any unused
coordinate of a retest whose ratio node is retained. -/
theorem retest_unbalanced_unused_rows (R : PrimitiveRetest A A')
    (old : MixedUnbalancedGeometry A d) (new : MixedUnbalancedGeometry A' d)
    (ratio : new.ratioNode = R.oldNode old.ratioNode)
    (j : Fin M) (inserted : j ∉ range R.oldNode) :
    (∀ c, new.clockRow c j = 0) ∧
      (∀ c l, new.clockRow c l ≠ 0 → F'.coefficient l j = 0) ∧
      F'.coefficient new.ratioNode j = 0 := by
  have clock (c : Fin 2) : new.clockRow c =
      exponentCoordinates M (R.insertion.map (exponentOfCoordinates m (old.clockRow c))) :=
    (retest_primary_clock R c (old.primary_eq c) (new.primary_eq c)).1
  have fresh (c : Fin 2) (l : Fin M) (outside : l ∉ range R.oldNode) : new.clockRow c l = 0 :=
    (congrFun (clock c) l).trans (R.exponent_zero_elsewhere (old.clockRow c) l outside)
  have retainedRow (i : Fin m) (oldDep : i ∉ range F.freeNode)
      (newDep : R.oldNode i ∉ range F'.freeNode) : F'.coefficient (R.oldNode i) j = 0 :=
    (congrFun (retest_scale_row R.toRetestCoordinates i oldDep newDep).1 j).trans
      (R.exponent_zero_elsewhere (F.coefficient i) j inserted)
  refine ⟨fun c => fresh c j inserted, ?_, ?_⟩
  · intro c l active
    have kept : l ∈ range R.oldNode := by
      by_contra outside
      exact active (fresh c l outside)
    obtain ⟨i, rfl⟩ := kept
    have keptClock : new.clockRow c (R.oldNode i) = old.clockRow c i :=
      (congrFun (clock c) _).trans (R.exponent_coordinates (old.clockRow c) i)
    exact retainedRow i ((A.primary (old.primaryIndex c)).primary_logs i fun zero =>
      active (keptClock.trans zero)) ((A'.primary (new.primaryIndex c)).primary_logs _ active)
  · change F'.coefficient new.ratioNode j = 0
    rw [ratio]
    exact retainedRow old.ratioNode old.ratio_dependent (ratio ▸ new.ratio_dependent)

#print axioms retest_unbalanced_unused_rows

end Hilbert16.MixedLayers
