import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.DependentBackgroundGaps
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.PromotionLog
import Hilbert16.FlagSequences.SuffixAffine
/-! # Ordered parent scales from an ordered suffix -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Hilbert16.FlagSequences Filter Set
open scoped Topology

private theorem dependentGap_leading {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) {i j : Fin m} (order : i < j)
    (hi : i ∉ range F.freeNode) (hj : j ∉ range F.freeNode) :
    ∃ first : Fin m, i < first ∧
      0 < F.coefficient i first - F.coefficient j first ∧
      ∀ l, l < first → F.coefficient i l - F.coefficient j l = 0 := by
  let c : Space m := fun l => F.coefficient i l - F.coefficient j l
  let background : ℕ → ℝ := fun q => A.background q i - A.background q j
  have converges : Tendsto background atTop (𝓝 (A.backgroundLimit i - A.backgroundLimit j)) :=
    ((tendsto_pi_nhds.mp A.background_converges) i).sub
      ((tendsto_pi_nhds.mp A.background_converges) j)
  have logGap (q : ℕ) : Real.log (A.scale q i) - Real.log (A.scale q j) =
      (∑ l, c l * A.scale q l) + background q := by
    rw [A.exact_dependency q i hi, A.exact_dependency q j hj]
    simp only [c, background, sub_mul, Finset.sum_sub_distrib]
    ring
  obtain ⟨first, positive, before⟩ := divergent_affine_leading (orderedOfFlag A)
    _ (original_log_gap_divergent A i j order) c background _ converges logGap
  have after : i < first := by
    by_contra h
    have earlier : first ≤ i := le_of_not_gt h
    have zero : c first = 0 := by
      simp only [c, F.triangular i first earlier, F.triangular j first (earlier.trans order.le), sub_self]
    rw [zero] at positive
    exact (lt_irrefl _ positive)
  exact ⟨first, after, positive, before⟩

/-- The leading child controls a dependent logarithm after the scales
at and below that child have been ordered. Source: 02-flags.tex:232–247. -/
theorem leading_limit_of_ordered_suffix {ι : Type} {m k : ℕ} {F : FlagSignature m k}
    {l : Filter ι} (scale : Fin m → ι → ℝ) (background : Fin m → ι → ℝ)
    {i first : Fin m} (child : LeadingChild F i first)
    (positive : ∀ t, 0 < scale first t) (diverges : Tendsto (scale first) l atTop)
    (separated : ∀ j, first < j → Tendsto (fun t => scale j t / scale first t) l (𝓝 0))
    (dependency : ∀ᶠ t in l,
      Real.log (scale i t) = (∑ j, F.coefficient i j * scale j t) + background i t)
    (bounded : ∃ B : ℝ, ∀ᶠ t in l, |background i t| ≤ B) :
    Tendsto (fun t => Real.log (scale i t) / scale first t) l (𝓝 (F.coefficient i first)) :=
  (suffix_affine_limit scale first positive diverges separated
    (F.coefficient i) child.2.2.2 (background i) bounded).congr'
      (dependency.mono fun t he => congrArg (· / scale first t) he.symm)

/-- Two free-node comparisons suffice for the descending construction
of an ordered hierarchy with bounded ordinary backgrounds.
Source: 02-flags.tex:197–259,288–337. -/
theorem orderedScales_of_freeComparisons {ι : Type} {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F)
    {l : Filter ι} (scale : Fin m → ι → ℝ) (background : Fin m → ι → ℝ)
    (positive : ∀ i t, 0 < scale i t)
    (freeDiverges : ∀ i ∈ range F.freeNode, Tendsto (scale i) l atTop)
    (dependency : ∀ i ∉ range F.freeNode, ∀ᶠ t in l,
      Real.log (scale i t) = (∑ j, F.coefficient i j * scale j t) + background i t)
    (bounded : ∀ i, ∃ B : ℝ, ∀ᶠ t in l, |background i t| ≤ B)
    (freeAdjacent : ∀ i d : Fin m, i ∈ range F.freeNode → d.val = i.val + 1 →
      (∀ j, i < j → Tendsto (scale j) l atTop ∧
        ∀ p, j < p → Tendsto (fun t => scale p t / scale j t) l (𝓝 0)) →
      Tendsto (fun t => scale d t / scale i t) l (𝓝 0))
    (freeBeforeChild : ∀ i j p : Fin m, i < j → j ∈ range F.freeNode → j < p →
      LeadingChild F i p → Tendsto (fun t => Real.log (scale j t) / scale p t) l (𝓝 0)) :
    ∀ i, Tendsto (scale i) l atTop ∧
      ∀ j, i < j → Tendsto (fun t => scale j t / scale i t) l (𝓝 0) := by
  have step : ∀ r : ℕ, ∀ i : Fin m, m - i.val = r →
      Tendsto (scale i) l atTop ∧
        ∀ j, i < j → Tendsto (fun t => scale j t / scale i t) l (𝓝 0) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro i ir
      have later (j : Fin m) (ij : i < j) :
          Tendsto (scale j) l atTop ∧
            ∀ p, j < p → Tendsto (fun t => scale p t / scale j t) l (𝓝 0) :=
        ih (m - j.val) (by have := j.isLt; omega) j rfl
      by_cases hi : i ∈ range F.freeNode
      · refine ⟨freeDiverges i hi, fun j ij => ?_⟩
        let d : Fin m := ⟨i.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt ij) j.isLt⟩
        have id : i < d := Nat.lt_succ_self _
        have adjacent := freeAdjacent i d hi rfl later
        rcases (show d ≤ j from Nat.succ_le_of_lt ij).eq_or_lt with eq | lt
        · simpa only [eq] using adjacent
        · have product := ((later d id).2 j lt).mul adjacent
          simp only [mul_zero] at product
          refine product.congr fun t => ?_
          field_simp [(positive d t).ne']
      · obtain ⟨first, after, lead, before⟩ := F.leading i hi
        have child : LeadingChild F i first := ⟨hi, after, lead, before⟩
        have head := (later first after).1
        have logLimit : Tendsto (fun t => Real.log (scale i t) / scale first t) l
            (𝓝 (F.coefficient i first)) :=
          leading_limit_of_ordered_suffix scale background child (positive first) head
            (later first after).2 (dependency i hi) (bounded i)
        have logDiv := divergent_of_positive_ratio head lead logLimit
        refine ⟨(Real.tendsto_exp_atTop.comp logDiv).congr'
          (Eventually.of_forall fun t => Real.exp_log (positive i t)), ?_⟩
        intro j ij
        by_cases hj : j ∈ range F.freeNode
        · have logSmall : Tendsto (fun t => Real.log (scale j t) / scale first t) l (𝓝 0) := by
            rcases lt_trichotomy j first with lt | eq | lt
            · exact freeBeforeChild i j first ij hj lt child
            · rw [eq]
              exact divergent_log_div_self head
            · exact log_ratio_zero_of_scale_ratio _ _ (positive j) (freeDiverges j hj)
                ((later first after).2 j lt)
          have normalized : Tendsto (fun t =>
              (Real.log (scale i t) - Real.log (scale j t)) / scale first t)
              l (𝓝 (F.coefficient i first)) := by
            simpa only [sub_div, sub_zero] using logLimit.sub logSmall
          exact ratio_zero_of_log_gap _ _ (positive i) (positive j)
            (divergent_of_positive_ratio head lead normalized)
        · obtain ⟨h, after', lead', before'⟩ := dependentGap_leading A ij hi hj
          let c : Space m := fun p => F.coefficient i p - F.coefficient j p
          obtain ⟨Bi, bi⟩ := bounded i
          obtain ⟨Bj, bj⟩ := bounded j
          have bd : ∃ B : ℝ, ∀ᶠ t in l, |background i t - background j t| ≤ B := by
            refine ⟨Bi + Bj, ?_⟩
            filter_upwards [bi, bj] with t hit hjt
            have tri : |background i t - background j t| ≤ |background i t| + |background j t| := by
              simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (background i t) 0 (background j t)
            exact tri.trans (add_le_add hit hjt)
          have head' := (later h after').1
          have normalized : Tendsto (fun t =>
              (Real.log (scale i t) - Real.log (scale j t)) / scale h t) l (𝓝 (c h)) := by
            refine (suffix_affine_limit scale h (positive h) head' (later h after').2 c before'
              (fun t => background i t - background j t) bd).congr' ?_
            filter_upwards [dependency i hi, dependency j hj] with t hit hjt
            rw [hit, hjt]
            simp only [c, sub_mul, Finset.sum_sub_distrib]
            congr 1
            ring
          exact ratio_zero_of_log_gap _ _ (positive i) (positive j)
            (divergent_of_positive_ratio head' lead' normalized)
  exact fun i => step _ i rfl

/-- Changing bounded ordinary backgrounds along a new path preserves
the scale hierarchy when the only free node is last. The independent
free scale may diverge along any filter. Source: 02-flags.tex:197–259. -/
theorem orderedScales_of_lastFree {ι : Type} {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F)
    (last : ∀ i ∈ range F.freeNode, ∀ j : Fin m, j ≤ i)
    {l : Filter ι} (scale : Fin m → ι → ℝ) (background : Fin m → ι → ℝ)
    (positive : ∀ i t, 0 < scale i t)
    (freeDiverges : ∀ i ∈ range F.freeNode, Tendsto (scale i) l atTop)
    (dependency : ∀ i ∉ range F.freeNode, ∀ᶠ t in l,
      Real.log (scale i t) = (∑ j, F.coefficient i j * scale j t) + background i t)
    (bounded : ∀ i, ∃ B : ℝ, ∀ᶠ t in l, |background i t| ≤ B) :
    ∀ i, Tendsto (scale i) l atTop ∧
      ∀ j, i < j → Tendsto (fun t => scale j t / scale i t) l (𝓝 0) := by
  refine orderedScales_of_freeComparisons A scale background positive freeDiverges dependency bounded ?_ ?_
  · intro i d hi next _
    exact (not_lt_of_ge (last i hi d) (show i.val < d.val by omega)).elim
  · intro _ j p _ hj jp _
    exact (not_lt_of_ge (last j hj p) jp).elim

#print axioms orderedScales_of_freeComparisons
#print axioms orderedScales_of_lastFree

end Hilbert16.LocalElimination
