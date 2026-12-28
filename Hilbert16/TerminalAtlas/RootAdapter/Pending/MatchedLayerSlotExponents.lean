import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.Pending.LayerClockPrimary
import Hilbert16.OneRateLayers.Pending.RetestPrimaryClock
import Hilbert16.OneRateLayers.Pending.RetestScaleRow
import Hilbert16.Retest.FlagInsertion
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedOneRateSlots
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedOneRateUnusedExponents
/-! # The shift exponents of the retained layer argument slots

The primary row and all dependent rows at its used nodes are inserted
old rows. The leading product, inverse clock, and used ratios take the
same differences of those rows as before the insertion.
Source: `04-calculus.tex:1107–1124`, `07-regular.tex:433–459`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k M N L a : ℕ} {F : FlagSignature m k} {F' : FlagSignature M L}
  {b : Space n} {b' : Space N} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' N b'}
  {K : ScalarKernel a} {S : LayerSpec} {C : LayerCertificate K S}
  {A : PrimitiveFlagMap (.layer S C) D} {A' : PrimitiveFlagMap (.layer S C) D'}

/-- The selected layer slots have the inserted old exponents. -/
theorem layerExponent_retest_retained (R : PrimitiveRetest A A')
    (lead : layerLeadNode A' = R.oldNode (layerLeadNode A)) (t : Fin (m + 3)) :
    layerExponent A' (oneRateRetainedSlots R.oldNode t) =
      exponentCoordinates M (R.insertion.map (exponentOfCoordinates m (layerExponent A t))) := by
  classical
  have clock := (retest_primary_clock R 0 (layer_clock_primary A).choose_spec
    (layer_clock_primary A').choose_spec).1
  change (layerPrimary A').coefficient =
    exponentCoordinates M (R.insertion.map (exponentOfCoordinates m (layerPrimary A).coefficient)) at clock
  have keptClock (i : Fin m) : (layerPrimary A').coefficient (R.oldNode i) =
      (layerPrimary A).coefficient i :=
    (congrFun clock _).trans (R.exponent_coordinates _ i)
  have keptRow (l : Fin m) (used : (layerPrimary A).coefficient l ≠ 0) (i : Fin m) :
      F'.coefficient (R.oldNode l) (R.oldNode i) = F.coefficient l i := by
    have oldDep := (layerPrimary A).primary_logs l used
    have fineDep := (layerPrimary A').primary_logs (R.oldNode l) (fun zero => used ((keptClock l).symm.trans zero))
    exact (congrFun (retest_scale_row R.toRetestCoordinates l oldDep fineDep).1 _).trans
      (R.exponent_coordinates _ i)
  have keptLead (i : Fin m) : F'.coefficient (layerLeadNode A') (R.oldNode i) =
      F.coefficient (layerLeadNode A) i := by
    rw [lead]
    exact keptRow _ (layerLeadCoeff_pos A).ne' i
  have usedRatio (l : Fin m) : LayerRatioUsed A' (R.oldNode l) ↔ LayerRatioUsed A l := by
    unfold LayerRatioUsed
    rw [lead, keptClock]
    constructor
    · exact fun used => ⟨fun eq => used.1 (congrArg (R.oldNode : Fin m → Fin M) eq), used.2⟩
    · exact fun used => ⟨fun eq => used.1 (R.oldNode.injective eq), used.2⟩
  funext l
  by_cases kept : l ∈ range R.oldNode
  · obtain ⟨i, rfl⟩ := kept
    rw [R.exponent_coordinates]
    rcases oneRateSlot_cases t with rfl | rfl | rfl | ⟨u, rfl⟩
    · simp [layerExponent, keptClock]
    · simp [layerExponent, keptClock, keptLead]
    · have oldTwo : 2 % (m + 3) = 2 := Nat.mod_eq_of_lt (by omega : 2 < m + 3)
      have fineTwo : 2 % (M + 3) = 2 := Nat.mod_eq_of_lt (by omega : 2 < M + 3)
      simp [layerExponent, oldTwo, fineTwo, keptLead]
    · have large : 3 ≤ (layerRatioIndex u).val := by
        change 3 ≤ u.val + 3
        omega
      have large' : 3 ≤ (layerRatioIndex (R.oldNode u)).val := by
        change 3 ≤ (R.oldNode u).val + 3
        omega
      have slot : layerRatioNode (layerRatioIndex u) large = u := Fin.ext (by
        change u.val + 3 - 3 = u.val
        omega)
      have slot' : layerRatioNode (layerRatioIndex (R.oldNode u)) large' = R.oldNode u := Fin.ext (by
        change (R.oldNode u).val + 3 - 3 = (R.oldNode u).val
        omega)
      simp only [oneRateRetainedSlots_layerRatioIndex, layerExponent]
      have oldZero : (layerRatioIndex u).val ≠ 0 := by omega
      have oldOne : (layerRatioIndex u).val ≠ 1 := by omega
      have oldTwo : (layerRatioIndex u).val ≠ 2 := by omega
      have newZero : (layerRatioIndex (R.oldNode u)).val ≠ 0 := by omega
      have newOne : (layerRatioIndex (R.oldNode u)).val ≠ 1 := by omega
      have newTwo : (layerRatioIndex (R.oldNode u)).val ≠ 2 := by omega
      simp only [oldZero, oldOne, oldTwo, newZero, newOne, newTwo, ite_false,
        dite_eq_left large, dite_eq_left large', slot, slot', usedRatio]
      by_cases used : LayerRatioUsed A u
      · simp [used, keptLead, keptRow u used.2]
      · simp [used, keptClock]
  · rw [R.exponent_zero_elsewhere _ _ kept]
    exact layerExponent_retest_unused R l kept _

#print axioms layerExponent_retest_retained

end Hilbert16.OneRateLayers
