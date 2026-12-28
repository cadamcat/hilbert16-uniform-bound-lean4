import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Iterate
import Mathlib.Logic.Relation
import Hilbert16.Separation.Flags
/-!
Height blocks of a finite logarithmic flag are consecutive equivalence classes.
A dependent node and its leading child have the same height, and following
leading children reaches a free node in that block. These are the structural
claims following the flag definition in §2, lines 63–73.
-/

open Set Filter
open scoped Topology

namespace Hilbert16.Separation

universe u
variable {ι : Type u} {l : Filter ι} {m : ℕ}

/-- Later ordered scales are eventually no larger than earlier ones. -/
theorem OrderedScaleFamily.eventually_le_of_le (S : OrderedScaleFamily l m)
    {i j : Fin m} (hij : i ≤ j) : ∀ᶠ t in l, S.value j t ≤ S.value i t := by
  rcases lt_or_eq_of_le hij with hij | rfl
  · filter_upwards [(S.separated i j hij).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht
    have hlt : S.value j t < S.value i t := by
      simpa only [one_mul] using (div_lt_iff₀ (S.positive i t)).mp ht
    exact hlt.le
  · exact Eventually.of_forall fun _ => le_rfl

namespace LogarithmicFlag

/-- Height comparability is reflexive. -/
theorem sameHeight_refl (F : LogarithmicFlag l m) (i : Fin m) : F.SameHeight i i :=
  ⟨⟨0, Eventually.of_forall fun _ => le_rfl⟩,
    ⟨0, Eventually.of_forall fun _ => le_rfl⟩⟩

/-- Height comparability is symmetric. -/
theorem sameHeight_symm (F : LogarithmicFlag l m) {i j : Fin m}
    (h : F.SameHeight i j) : F.SameHeight j i := ⟨h.2, h.1⟩

/-- Composing fixed finite exponential bounds proves transitivity. -/
theorem sameHeight_trans (F : LogarithmicFlag l m) {i j k : Fin m}
    (hij : F.SameHeight i j) (hjk : F.SameHeight j k) : F.SameHeight i k := by
  constructor
  · obtain ⟨p, hp⟩ := hij.1
    obtain ⟨q, hq⟩ := hjk.1
    refine ⟨p + q, ?_⟩
    filter_upwards [hp, hq] with t hpt hqt
    rw [Function.iterate_add_apply]
    exact hpt.trans ((Real.exp_monotone.iterate p) hqt)
  · obtain ⟨p, hp⟩ := hjk.2
    obtain ⟨q, hq⟩ := hij.2
    refine ⟨p + q, ?_⟩
    filter_upwards [hp, hq] with t hpt hqt
    rw [Function.iterate_add_apply]
    exact hpt.trans ((Real.exp_monotone.iterate p) hqt)

/-- Height comparability is an equivalence relation. -/
theorem sameHeight_equivalence (F : LogarithmicFlag l m) : Equivalence F.SameHeight :=
  ⟨F.sameHeight_refl, F.sameHeight_symm, F.sameHeight_trans⟩

/-- Every scale between two members of a height block is in that block. -/
theorem sameHeight_of_between (F : LogarithmicFlag l m) {i j k : Fin m}
    (hij : i ≤ j) (hjk : j ≤ k) (hik : F.SameHeight i k) :
    F.SameHeight i j ∧ F.SameHeight j k := by
  have hijHeight : F.SameHeight i j := by
    constructor
    · obtain ⟨N, hN⟩ := hik.1
      refine ⟨N, ?_⟩
      filter_upwards [hN, F.scales.eventually_le_of_le hjk] with t hNt ht
      exact hNt.trans ((Real.exp_monotone.iterate N) ht)
    · exact ⟨0, F.scales.eventually_le_of_le hij⟩
  exact ⟨hijHeight, F.sameHeight_trans (F.sameHeight_symm hijHeight) hik⟩

/-- The exact triangular logarithm puts a dependent scale and its leading child
in the same height block. Fixed leading coefficients are absorbed by two iterates. -/
theorem sameHeight_leading (F : LogarithmicFlag l m)
    {i : Fin m} {r : TriangularRelation m i} (hr : F.node i = some r) :
    F.SameHeight i r.leading := by
  have hlog := (F.tendsto_log_div_leading hr).eventually
    (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  have hexp : Tendsto (fun t => Real.exp (F.scales.value r.leading t) /
      F.scales.value r.leading t) l atTop := by
    simpa only [Function.comp_def, pow_one] using
      (Real.tendsto_exp_div_pow_atTop 1).comp (F.scales.divergent r.leading)
  constructor
  · refine ⟨2, ?_⟩
    filter_upwards [hlog, hexp.eventually (eventually_ge_atTop
      (2 * r.coefficient r.leading))] with t hlogt hexpt
    have hlog' : Real.log (F.scales.value i t) <
        2 * (r.coefficient r.leading * F.scales.value r.leading t) :=
      (div_lt_iff₀ (mul_pos r.leading_pos (F.scales.positive r.leading t))).mp hlogt
    have hexp' : (2 * r.coefficient r.leading) * F.scales.value r.leading t ≤
        Real.exp (F.scales.value r.leading t) :=
      (le_div_iff₀ (F.scales.positive r.leading t)).mp hexpt
    have hbound : Real.log (F.scales.value i t) ≤
        Real.exp (F.scales.value r.leading t) := by nlinarith
    change F.scales.value i t ≤ Real.exp (Real.exp (F.scales.value r.leading t))
    calc
      F.scales.value i t = Real.exp (Real.log (F.scales.value i t)) :=
        (Real.exp_log (F.scales.positive i t)).symm
      _ ≤ Real.exp (Real.exp (F.scales.value r.leading t)) := Real.exp_le_exp.mpr hbound
  · exact ⟨0, F.scales.eventually_le_of_le r.later.le⟩

/-- An edge follows the specified leading child of a dependent node. -/
def LeadingStep (F : LogarithmicFlag l m) (i j : Fin m) : Prop :=
  ∃ r, F.node i = some r ∧ r.leading = j

/-- Each leading-child chain reaches a free node in its original height block.
Reachability records an actual finite sequence of leading-child edges. -/
theorem exists_free_leading_descendant (F : LogarithmicFlag l m) (i : Fin m) :
    ∃ j : Fin m, Relation.ReflTransGen F.LeadingStep i j ∧ F.IsFree j ∧ F.SameHeight i j := by
  have h : ∀ n : ℕ, ∀ k : Fin m, m - k.val = n →
      ∃ j : Fin m, Relation.ReflTransGen F.LeadingStep k j ∧ F.IsFree j ∧
        F.SameHeight k j := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro k hk
      cases hnode : F.node k with
      | none => exact ⟨k, .refl, hnode, F.sameHeight_refl k⟩
      | some r =>
        have hlater : k.val < r.leading.val := r.later
        have hlt : m - r.leading.val < n := by
          have hindex := r.leading.isLt
          omega
        obtain ⟨j, hpath, hfree, hheight⟩ := ih (m - r.leading.val) hlt r.leading rfl
        refine ⟨j, ?_, hfree, F.sameHeight_trans (F.sameHeight_leading hnode) hheight⟩
        exact Relation.ReflTransGen.head ⟨r, hnode, rfl⟩ hpath
  exact h (m - i.val) i rfl

end LogarithmicFlag
end Hilbert16.Separation

#print axioms Hilbert16.Separation.OrderedScaleFamily.eventually_le_of_le
#print axioms Hilbert16.Separation.LogarithmicFlag.sameHeight_equivalence
#print axioms Hilbert16.Separation.LogarithmicFlag.sameHeight_of_between
#print axioms Hilbert16.Separation.LogarithmicFlag.sameHeight_leading
#print axioms Hilbert16.Separation.LogarithmicFlag.exists_free_leading_descendant
