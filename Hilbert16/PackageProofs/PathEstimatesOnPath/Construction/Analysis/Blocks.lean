import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
/-!
# Height blocks, leading children and cap ownership

Elementary structure of a selected flag sequence: height comparability is an
equivalence relation with consecutive classes, a dependent node and its
leading child have the same height, and in a saturated sequence the free
nodes between the last dependent node of a block and its leading child are
exactly the nodes owning a cap, with a unique owner.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-! ### Leading children -/

theorem leadingChild_unique {i j j' : Fin m} (h : LeadingChild F i j) (h' : LeadingChild F i j') :
    j = j' := by
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · exact absurd (h'.2.2.2 j hlt) (ne_of_gt h.2.2.1)
  · exact heq
  · exact absurd (h.2.2.2 j' hgt) (ne_of_gt h'.2.2.1)

theorem exists_leadingChild {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    ∃ j, LeadingChild F i j := by
  obtain ⟨j, hij, hpos, hzero⟩ := F.leading i hi
  exact ⟨j, hi, hij, hpos, hzero⟩

/-- The leading child of a dependent node. -/
def leadingOf (i : Fin m) (hi : i ∉ Set.range F.freeNode) : Fin m :=
  (exists_leadingChild hi).choose

theorem leadingChild_leadingOf {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    LeadingChild F i (leadingOf i hi) :=
  (exists_leadingChild hi).choose_spec

/-- The last node of a nonempty flag is free. -/
theorem last_mem_range {i : Fin m} (hi : i.val + 1 = m) : i ∈ Set.range F.freeNode := by
  by_contra h
  obtain ⟨j, hij, -, -⟩ := F.leading i h
  have := j.isLt
  simp only [Fin.lt_def] at hij
  omega

/-! ### Scale comparisons along a selected sequence -/

variable (A : FlagSequence F)

theorem eventually_scale_lt {i j : Fin m} (hij : i < j) :
    ∀ᶠ q in atTop, A.scale q j < A.scale q i := by
  filter_upwards [(A.hierarchy i j hij).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with q hq
  have := A.positive q i
  rwa [div_lt_one this] at hq

theorem eventually_scale_le {i j : Fin m} (hij : i ≤ j) :
    ∀ᶠ q in atTop, A.scale q j ≤ A.scale q i := by
  rcases lt_or_eq_of_le hij with hij | rfl
  · exact (eventually_scale_lt A hij).mono fun _ h => h.le
  · exact Eventually.of_forall fun _ => le_rfl

theorem sameHeight_refl (i : Fin m) : SameHeight A i i :=
  ⟨⟨0, Eventually.of_forall fun _ => le_rfl⟩, ⟨0, Eventually.of_forall fun _ => le_rfl⟩⟩

theorem sameHeight_symm {i j : Fin m} (h : SameHeight A i j) : SameHeight A j i := ⟨h.2, h.1⟩

theorem sameHeight_trans {i j l : Fin m} (hij : SameHeight A i j) (hjl : SameHeight A j l) :
    SameHeight A i l := by
  constructor
  · obtain ⟨p, hp⟩ := hij.1
    obtain ⟨r, hr⟩ := hjl.1
    refine ⟨p + r, ?_⟩
    filter_upwards [hp, hr] with q hpq hrq
    rw [Function.iterate_add_apply]
    exact hpq.trans ((Real.exp_monotone.iterate p) hrq)
  · obtain ⟨p, hp⟩ := hjl.2
    obtain ⟨r, hr⟩ := hij.2
    refine ⟨p + r, ?_⟩
    filter_upwards [hp, hr] with q hpq hrq
    rw [Function.iterate_add_apply]
    exact hpq.trans ((Real.exp_monotone.iterate p) hrq)

theorem sameHeight_of_between {i j l : Fin m} (hij : i ≤ j) (hjl : j ≤ l)
    (hil : SameHeight A i l) : SameHeight A i j ∧ SameHeight A j l := by
  have h : SameHeight A i j := by
    constructor
    · obtain ⟨N, hN⟩ := hil.1
      refine ⟨N, ?_⟩
      filter_upwards [hN, eventually_scale_le A hjl] with q hNq hq
      exact hNq.trans ((Real.exp_monotone.iterate N) hq)
    · exact ⟨0, eventually_scale_le A hij⟩
  exact ⟨h, sameHeight_trans A (sameHeight_symm A h) hil⟩

/-- A convergent background sequence is eventually bounded in absolute value. -/
theorem eventually_abs_background_le (i : Fin m) :
    ∀ᶠ q in atTop, |A.background q i| ≤ |A.backgroundLimit i| + 1 := by
  have h : Tendsto (fun q => A.background q i) atTop (𝓝 (A.backgroundLimit i)) :=
    (continuous_apply i).continuousAt.tendsto.comp A.background_converges
  filter_upwards [h.eventually (Metric.ball_mem_nhds _ one_pos)] with q hq
  rw [Real.dist_eq] at hq
  have := abs_sub_abs_le_abs_sub (A.background q i) (A.backgroundLimit i)
  linarith

/-- The logarithm of a dependent scale is at most a fixed multiple of its
leading child scale. -/
theorem eventually_log_le_leading {d j : Fin m} (h : LeadingChild F d j) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ q in atTop, Real.log (A.scale q d) ≤ K * A.scale q j := by
  refine ⟨(∑ l, |F.coefficient d l|) + |A.backgroundLimit d| + 2, by positivity, ?_⟩
  have hle : ∀ l : Fin m, ∀ᶠ q in atTop, j ≤ l → A.scale q l ≤ A.scale q j := by
    intro l
    by_cases hjl : j ≤ l
    · exact (eventually_scale_le A hjl).mono fun _ hq _ => hq
    · exact Eventually.of_forall fun _ h' => absurd h' hjl
  have hall : ∀ᶠ q in atTop, ∀ l : Fin m, j ≤ l → A.scale q l ≤ A.scale q j :=
    eventually_all.2 hle
  have hone : ∀ᶠ q in atTop, 1 ≤ A.scale q j :=
    (A.diverges j).eventually (eventually_ge_atTop 1)
  filter_upwards [hall, hone, eventually_abs_background_le A d] with q hq h1 hb
  rw [A.exact_dependency q d h.1]
  have hterm : ∀ l, F.coefficient d l * A.scale q l ≤ |F.coefficient d l| * A.scale q j := by
    intro l
    by_cases hjl : j ≤ l
    · calc F.coefficient d l * A.scale q l ≤ |F.coefficient d l| * A.scale q l :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (A.positive q l).le
        _ ≤ |F.coefficient d l| * A.scale q j :=
            mul_le_mul_of_nonneg_left (hq l hjl) (abs_nonneg _)
    · push Not at hjl
      rw [h.2.2.2 l hjl, zero_mul]
      exact mul_nonneg (abs_nonneg _) (A.positive q j).le
  have hsum := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => hterm l)
  rw [← Finset.sum_mul] at hsum
  have hbq : A.background q d ≤ (|A.backgroundLimit d| + 2) * A.scale q j := by
    have := le_abs_self (A.background q d)
    have h2 : (|A.backgroundLimit d| + 2) * 1 ≤ (|A.backgroundLimit d| + 2) * A.scale q j :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  linarith

/-- A dependent node and its leading child have the same height. -/
theorem sameHeight_leading {d j : Fin m} (h : LeadingChild F d j) : SameHeight A d j := by
  obtain ⟨K, hK, hlog⟩ := eventually_log_le_leading A h
  have hexp : ∀ᶠ q in atTop, K * A.scale q j ≤ Real.exp (A.scale q j) := by
    have h2 : Tendsto (fun q => A.scale q j) atTop atTop := A.diverges j
    filter_upwards [h2.eventually (eventually_ge_atTop (2 * K))] with q hq
    have hq0 : 0 ≤ A.scale q j := (A.positive q j).le
    have := Real.quadratic_le_exp_of_nonneg hq0
    nlinarith
  constructor
  · refine ⟨2, ?_⟩
    filter_upwards [hlog, hexp] with q hq hq'
    change A.scale q d ≤ Real.exp (Real.exp (A.scale q j))
    calc A.scale q d = Real.exp (Real.log (A.scale q d)) := (Real.exp_log (A.positive q d)).symm
      _ ≤ _ := Real.exp_le_exp.2 (hq.trans hq')
  · exact ⟨0, eventually_scale_le A h.2.1.le⟩

/-! ### Saturated blocks -/

variable {A}

/-- A free node and a later dependent node have different heights. -/
theorem not_sameHeight_free_dependent (hA : Saturated A) {l n : Fin m}
    (hl : l ∈ Set.range F.freeNode) (hn : n ∉ Set.range F.freeNode) (hln : l < n) :
    ¬ SameHeight A l n := by
  intro h
  have := (hA.2 n l hn hl (sameHeight_symm A h)).1
  exact absurd hln (not_lt.2 this.le)

/-- In a saturated sequence, a dependent node followed by a free node is the
last dependent node of its block. -/
theorem last_dependent (hA : Saturated A) {d : Fin m} (_hd : d ∉ Set.range F.freeNode)
    {d₁ : Fin m} (hd₁ : d₁.val = d.val + 1) (hfree : d₁ ∈ Set.range F.freeNode) :
    ∀ e, SameHeight A d e → e ∉ Set.range F.freeNode → e ≤ d := by
  intro e he hedep
  by_contra hlt
  push Not at hlt
  have hd₁e : d₁ ≤ e := by
    simp only [Fin.lt_def] at hlt; rw [Fin.le_def]; omega
  have hdd₁ : d ≤ d₁ := by rw [Fin.le_def]; omega
  have hsame : SameHeight A d₁ e := (sameHeight_of_between A hdd₁ hd₁e he).2
  have := (hA.2 e d₁ hedep hfree (sameHeight_symm A hsame)).1
  exact absurd hd₁e (not_le.2 this)

/-- In a saturated sequence, every node strictly after a last dependent node
and up to its leading child is free. -/
theorem free_of_between_leading (hA : Saturated A) {d : Fin m} (_hd : d ∉ Set.range F.freeNode)
    {d₁ : Fin m} (hd₁ : d₁.val = d.val + 1) (hfree : d₁ ∈ Set.range F.freeNode)
    {c : Fin m} (hc : LeadingChild F d c) {e : Fin m} (hde : d < e) (hec : e ≤ c) :
    e ∈ Set.range F.freeNode := by
  by_contra hedep
  have hsame : SameHeight A d e := (sameHeight_of_between A hde.le hec (sameHeight_leading A hc)).1
  exact absurd (last_dependent hA _hd hd₁ hfree e hsame hedep) (not_le.2 hde)

/-- The free nodes between a last dependent node and its leading child own a
cap with that owner and child. -/
theorem capOwner_of_between (hA : Saturated A) {d : Fin m} (hd : d ∉ Set.range F.freeNode)
    {d₁ : Fin m} (hd₁ : d₁.val = d.val + 1) (hfree : d₁ ∈ Set.range F.freeNode)
    {c : Fin k} (hc : LeadingChild F d (F.freeNode c)) {i : Fin m} (hdi : d < i)
    (hic : i < F.freeNode c) : CapOwner A i d c :=
  ⟨(sameHeight_of_between A hdi.le hic.le (sameHeight_leading A hc)).1, hc, hic,
    last_dependent hA hd hd₁ hfree⟩

/-- Cap owners and their children are unique. -/
theorem capOwner_unique {i d d' : Fin m} {c c' : Fin k} (h : CapOwner A i d c)
    (h' : CapOwner A i d' c') : d = d' ∧ c = c' := by
  have hdd' : SameHeight A d d' := sameHeight_trans A h.1 (sameHeight_symm A h'.1)
  have h1 : d' ≤ d := h.2.2.2 d' hdd' h'.2.1.1
  have h2 : d ≤ d' := h'.2.2.2 d (sameHeight_symm A hdd') h.2.1.1
  have hd : d = d' := le_antisymm h2 h1
  subst hd
  exact ⟨rfl, F.freeNode.injective (leadingChild_unique h.2.1 h'.2.1)⟩

/-- A cap owner's node lies before its own position in the block. -/
theorem CapOwner.owner_lt (hA : Saturated A) {i d : Fin m} {c : Fin k}
    (h : CapOwner A i d c) (hi : i ∈ Set.range F.freeNode) : d < i :=
  (hA.2 d i h.2.1.1 hi h.1).1

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
