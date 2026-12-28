import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.FlagSequences.SuffixAffine
import Hilbert16.LocalElimination.Source.ParentChamberFreeBoundary
import Hilbert16.LocalElimination.Source.ParentChamberFreeInterval
import Hilbert16.LocalElimination.Source.ParentChamberScales
import Hilbert16.LocalElimination.Source.ParentChamberTowerBoundary
/-! # Ordered parent scales along an actual forward test -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Hilbert16.FlagSequences Filter Set
open scoped Topology

/-- The free logarithms of an actual continued test order the triangular
scales recomputed with arbitrary bounded ordinary backgrounds from the
same saturated flag. The clock can be pulled back to a product filter
to make the estimates uniform over an ordinary room.
Source: 02-flags.tex:197–259,288–337. -/
theorem orderedScales_of_forwardFreeRules {ι : Type} {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (saturated : Saturated A)
    (P : FreePath F) (rules : FollowsFreeRules P) (G : AngularGeometry P)
    {L : Filter ι} (clock : ι → ℝ) (forward : Tendsto clock L atTop)
    (scale : Fin m → ι → ℝ) (background : Fin m → ι → ℝ)
    (positive : ∀ i t, 0 < scale i t)
    (free : ∀ j : Fin k, ∀ᶠ t in L, scale (F.freeNode j) t = P.scale (F.freeNode j) (clock t))
    (dependency : ∀ i ∉ range F.freeNode, ∀ᶠ t in L,
      Real.log (scale i t) = (∑ j, F.coefficient i j * scale j t) + background i t)
    (bounded : ∀ i, ∃ B : ℝ, ∀ᶠ t in L, |background i t| ≤ B) :
    ∀ i, Tendsto (scale i) L atTop ∧
      ∀ j, i < j → Tendsto (fun t => scale j t / scale i t) L (𝓝 0) := by
  have freeDiverges (i : Fin m) (hi : i ∈ range F.freeNode) : Tendsto (scale i) L atTop := by
    obtain ⟨j, rfl⟩ := hi
    exact (Real.tendsto_exp_atTop.comp ((G.reference_diverges (F.freeNode j)).comp forward)).congr'
      ((free j).mono fun _ ht => ht.symm)
  have freeLog (j : Fin k) :
      ∀ᶠ t in L, Real.log (scale (F.freeNode j) t) = P.referenceLog (F.freeNode j) (clock t) :=
    (free j).mono fun t ht => by rw [ht, FreePath.scale, Real.log_exp]
  refine orderedScales_of_freeComparisons A scale background positive freeDiverges dependency bounded ?_ ?_
  · intro i d hi next suffix
    obtain ⟨j, rfl⟩ := hi
    have after : F.freeNode j < d := show (F.freeNode j).val < d.val by omega
    by_cases hd : d ∈ range F.freeNode
    · obtain ⟨p, rfl⟩ := hd
      apply ratio_zero_of_log_gap _ _ (positive _) (positive _)
      refine ((G.gap_diverges (F.freeNode j) (F.freeNode p) after).comp forward).congr' ?_
      filter_upwards [freeLog j, freeLog p] with t hj hp
      simp only [Function.comp_apply, hj, hp]
    · apply dependent_successor_ratio_of_free_rules P rules j d next hd clock forward scale positive free
      · exact fun h dh => (suffix h (after.trans_le dh)).1
      · intro h p dh child
        have ordered := suffix p (after.trans_le (dh.trans child.2.1.le))
        exact leading_limit_of_ordered_suffix scale background child (positive p) ordered.1
          ordered.2 (dependency h child.1) (bounded h)
  · intro i j p ij hj jp child
    have interval (d : Fin m) (jd : j ≤ d) (dp : d ≤ p) : d ∈ range F.freeNode :=
      leadingChild_free_interval A saturated child.1 hj child.2.2.2 ij jd dp
    have hp := interval p jp.le le_rfl
    obtain ⟨a, rfl⟩ := hj
    obtain ⟨b, rfl⟩ := hp
    refine ((free_interval_log_ratio P rules G _ _ jp.le interval).comp forward).congr' ?_
    filter_upwards [freeLog a, free b] with t ha hb
    simp only [Function.comp_apply, ha, hb]

#print axioms orderedScales_of_forwardFreeRules

end Hilbert16.LocalElimination
