import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
/-! # The leading coefficient of a dependent gap on the selected flag -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- The selected flag determines a positive first coefficient for the
signed gap of two dependent rows. Its position follows the earlier node
and is at or below that node's first child. The certificate uses the
original sequence before any ordinary background is prepared.
Source: `02-flags.tex:240–247,409–424,495–505`. -/
theorem FlagSequence.dependentGapLeading (A : FlagSequence F) {i j : Fin m}
    (ordered : i < j) (depI : i ∉ range F.freeNode) (depJ : j ∉ range F.freeNode) :
    ∃ c : Fin m, i < c ∧ 0 < F.coefficient i c - F.coefficient j c ∧
      (∀ l, l < c → F.coefficient i l - F.coefficient j l = 0) ∧
      ∀ e, LeadingChild F i e → e ≤ c := by
  classical
  let a := fun l => F.coefficient i l - F.coefficient j l
  let background := fun q => A.background q i - A.background q j
  let gap := fun q => Real.log (A.scale q i) - Real.log (A.scale q j)
  have backgroundLimit : Tendsto background atTop (𝓝 (A.backgroundLimit i - A.backgroundLimit j)) :=
    ((tendsto_pi_nhds.mp A.background_converges) i).sub
      ((tendsto_pi_nhds.mp A.background_converges) j)
  have ratio : Tendsto (fun q => A.scale q j / A.scale q i) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨A.hierarchy i j ordered,
      Eventually.of_forall fun q => div_pos (A.positive q j) (A.positive q i)⟩
  have large : Tendsto gap atTop atTop := by
    have h := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ratio)
    apply h.congr'
    filter_upwards with q
    change -(Real.log (A.scale q j / A.scale q i)) = _
    rw [Real.log_div (A.positive q j).ne' (A.positive q i).ne']
    exact neg_sub _ _
  have formula (q : ℕ) : gap q = ∑ l, a l * A.scale q l + background q := by
    dsimp only [gap, a, background]
    rw [A.exact_dependency q i depI, A.exact_dependency q j depJ]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  let support := Finset.univ.filter fun l : Fin m => a l ≠ 0
  have found : support.Nonempty := by
    by_contra absent
    have zero (l : Fin m) : a l = 0 := by
      by_contra nonzero
      exact absent ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, nonzero⟩⟩
    have same : gap = background := by
      funext q
      rw [formula q]
      simp only [zero, zero_mul, Finset.sum_const_zero, zero_add]
    rw [same] at large
    let L := A.backgroundLimit i - A.backgroundLimit j
    have small := backgroundLimit.eventually (Iio_mem_nhds (show L < L + 1 by linarith))
    obtain ⟨q, upper, lower⟩ := (small.and (large.eventually_ge_atTop (L + 1))).exists
    exact (not_lt_of_ge lower) upper
  let c := support.min' found
  have nonzero : a c ≠ 0 := (Finset.mem_filter.mp (support.min'_mem found)).2
  have earlier (l : Fin m) (hl : l < c) : a l = 0 := by
    by_contra nonzero
    have mem : l ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, nonzero⟩
    exact (not_le_of_gt hl) (support.min'_le l mem)
  have terms (l : Fin m) : Tendsto (fun q => a l * (A.scale q l / A.scale q c))
      atTop (𝓝 (if l = c then a c else 0)) := by
    rcases lt_trichotomy l c with lt | rfl | gt
    · simp [lt.ne, earlier l lt]
    · simp [div_self, fun q => (A.positive q c).ne']
    · simpa only [if_neg gt.ne', mul_zero] using tendsto_const_nhds.mul (A.hierarchy c l gt)
  have normalizedSum : Tendsto (fun q => ∑ l, a l * (A.scale q l / A.scale q c)) atTop (𝓝 (a c)) := by
    simpa using tendsto_finset_sum Finset.univ (fun l _ => terms l)
  have normalizedBackground : Tendsto (fun q => background q / A.scale q c) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
      backgroundLimit.mul (tendsto_inv_atTop_zero.comp (A.diverges c))
  have limit : Tendsto (fun q => gap q / A.scale q c) atTop (𝓝 (a c)) := by
    have h := normalizedSum.add normalizedBackground
    rw [add_zero] at h
    apply h.congr'
    filter_upwards with q
    change (∑ l, a l * (A.scale q l / A.scale q c)) + background q / A.scale q c =
      gap q / A.scale q c
    rw [formula q, add_div, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => (mul_div_assoc _ _ _).symm
  have positive : 0 < a c := by
    by_contra h
    have negative : a c < 0 := lt_of_le_of_ne (le_of_not_gt h) nonzero
    have eventuallyNeg := limit.eventually (Iio_mem_nhds negative)
    obtain ⟨q, hg, hn⟩ := ((large.eventually_gt_atTop 0).and eventuallyNeg).exists
    exact (not_lt_of_ge (div_pos hg (A.positive q c)).le) hn
  have after : i < c := by
    by_contra h
    have before : c ≤ i := le_of_not_gt h
    exact nonzero (by simp only [a, F.triangular i c before, F.triangular j c (before.trans ordered.le), sub_self])
  refine ⟨c, after, positive, earlier, ?_⟩
  intro e leading
  by_contra h
  have ce : c < e := lt_of_not_ge h
  have this : F.coefficient j c < 0 := by
    change 0 < F.coefficient i c - F.coefficient j c at positive
    rw [leading.2.2.2 c ce] at positive
    linarith only [positive]
  obtain ⟨f, _, fPositive, fEarlier⟩ := F.leading j depJ
  have fc : f < c := by
    rcases lt_trichotomy f c with hf | equal | hc
    · exact hf
    · rw [equal] at fPositive
      exact ((not_lt_of_ge fPositive.le) this).elim
    · rw [fEarlier c hc] at this
      exact (lt_irrefl _ this).elim
  have equal := earlier f fc
  change F.coefficient i f - F.coefficient j f = 0 at equal
  rw [leading.2.2.2 f (fc.trans ce)] at equal
  linarith only [fPositive, equal]

#print axioms FlagSequence.dependentGapLeading

/-- Read the positive first coefficient from the flag sequence that
supplies the selected free path. Source: `02-flags.tex:240–247,288–336`. -/
theorem FreePath.dependentGapLeading_of_followsFreeRules (P : FreePath F) (rules : FollowsFreeRules P)
    {i j : Fin m} (ordered : i < j) (depI : i ∉ range F.freeNode) (depJ : j ∉ range F.freeNode) :
    ∃ c : Fin m, i < c ∧ 0 < F.coefficient i c - F.coefficient j c ∧
      (∀ l, l < c → F.coefficient i l - F.coefficient j l = 0) ∧
      ∀ e, LeadingChild F i e → e ≤ c := by
  obtain ⟨A, _, _, _, _⟩ := rules
  exact FlagSequence.dependentGapLeading A ordered depI depJ

#print axioms FreePath.dependentGapLeading_of_followsFreeRules

end Hilbert16.CleanRoom
