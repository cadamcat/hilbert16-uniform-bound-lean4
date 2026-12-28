import Mathlib.Data.Finset.Sort
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedBackgroundStability.ScalarLimits
/-!
# Leading terms of exact logarithmic relations

An affine expression for a scale logarithm has a positive first coefficient,
and its first nonzero term occurs strictly after the scale being represented.
-/

noncomputable section

namespace Hilbert16.PackageProofs.InsertLogarithm

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- A convergent real sequence is eventually bounded in absolute value. -/
theorem eventually_abs_bound {b : ℕ → ℝ} {L : ℝ}
    (hb : Tendsto b atTop (𝓝 L)) : ∃ C : ℝ, ∀ᶠ q in atTop, |b q| ≤ C := by
  refine ⟨|L| + 1, ?_⟩
  exact (hb.abs.eventually (gt_mem_nhds (lt_add_one |L|))).mono fun _ h => h.le

/-- The first nonzero coefficient of an exact logarithmic relation is
positive and occurs after the represented scale. -/
theorem log_relation_leading {m k : ℕ} {F : FlagSignature m k} (S : FlagSequence F)
    (anchor : Fin m) (c : Space m) (b : ℕ → ℝ) (L : ℝ)
    (hb : Tendsto b atTop (𝓝 L))
    (heq : ∀ q, Real.log (S.scale q anchor) = (∑ i, c i * S.scale q i) + b q) :
    ∃ first : Fin m, anchor < first ∧ 0 < c first ∧ ∀ i, i < first → c i = 0 := by
  classical
  have hlog : Tendsto (fun q => Real.log (S.scale q anchor)) atTop atTop :=
    Real.tendsto_log_atTop.comp (S.diverges anchor)
  have hnonzero : ∃ i, c i ≠ 0 := by
    by_contra h
    have hc : ∀ i, c i = 0 := by simpa only [not_exists, not_not] using h
    have heq' : (fun q => Real.log (S.scale q anchor)) = b := by
      funext q
      simpa only [hc, zero_mul, Finset.sum_const_zero, zero_add] using heq q
    rw [heq'] at hlog
    obtain ⟨q, hq, hq'⟩ :=
      ((hlog.eventually_gt_atTop (L + 1)).and
        (hb.eventually (gt_mem_nhds (lt_add_one L)))).exists
    linarith
  let support := Finset.univ.filter (fun i => c i ≠ 0)
  have hsupport : support.Nonempty := by
    obtain ⟨i, hi⟩ := hnonzero
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let first := support.min' hsupport
  have hfirst : c first ≠ 0 := (Finset.mem_filter.mp (support.min'_mem hsupport)).2
  have hbefore : ∀ i, i < first → c i = 0 := by
    intro i hi
    by_contra hc
    have hmem : i ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩
    exact (not_le_of_gt hi) (support.min'_le i hmem)
  have haffine : Tendsto (fun q => Real.log (S.scale q anchor) /
      (c first * S.scale q first)) atTop (𝓝 1) := by
    simpa only [← heq] using Hilbert16.PackageProofs.BoundedBackgroundStability.affine_div_leading_limit
      (fun i q => S.scale q i) first (fun q => S.positive q first) (S.diverges first)
      (fun j hj => S.hierarchy first j hj) c hfirst hbefore b (eventually_abs_bound hb)
  have hpositive : 0 < c first := by
    obtain ⟨q, hq, hq'⟩ := ((hlog.eventually_gt_atTop 0).and
      (haffine.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
    by_contra hc
    have hcneg : c first < 0 := lt_of_le_of_ne (le_of_not_gt hc) hfirst
    have hneg := div_neg_of_pos_of_neg hq (mul_neg_of_neg_of_pos hcneg (S.positive q first))
    linarith
  have hlogsmall : Tendsto (fun q => Real.log (S.scale q anchor) / S.scale q anchor)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (S.diverges anchor)
  have hafter : anchor < first := by
    by_contra h
    have hle := le_of_not_gt h
    have hsmall : Tendsto (fun q => Real.log (S.scale q anchor) / S.scale q first)
        atTop (𝓝 0) := by
      rcases lt_or_eq_of_le hle with hlt | he
      · have h := hlogsmall.mul (S.hierarchy first anchor hlt)
        have heq' : (fun q => Real.log (S.scale q anchor) / S.scale q anchor *
            (S.scale q anchor / S.scale q first)) =
            (fun q => Real.log (S.scale q anchor) / S.scale q first) := by
          funext q
          field_simp [ne_of_gt (S.positive q anchor)]
        simpa only [heq', mul_zero] using h
      · simpa only [he] using hlogsmall
    have hzero : Tendsto (fun q => Real.log (S.scale q anchor) /
        (c first * S.scale q first)) atTop (𝓝 0) := by
      have heq' : (fun q => (Real.log (S.scale q anchor) / S.scale q first) / c first) =
          (fun q => Real.log (S.scale q anchor) / (c first * S.scale q first)) := by
        funext q
        rw [div_div, mul_comm (S.scale q first)]
      simpa only [heq', zero_div] using hsmall.div_const (c first)
    have : (0 : ℝ) = 1 := tendsto_nhds_unique hzero haffine
    norm_num at this
  exact ⟨first, hafter, hpositive, hbefore⟩

/-- Every nonzero term of an exact logarithmic relation has scale bounded
by a fixed multiple of the represented logarithm. -/
theorem log_relation_scale_bound {m k : ℕ} {F : FlagSignature m k}
    (S : FlagSequence F)
    (anchor : Fin m) (c : Space m) (b : ℕ → ℝ) (L : ℝ)
    (hb : Tendsto b atTop (𝓝 L))
    (heq : ∀ q, Real.log (S.scale q anchor) = (∑ i, c i * S.scale q i) + b q)
    (j : Fin m) (hj : c j ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop, S.scale q j ≤ C * Real.log (S.scale q anchor) := by
  obtain ⟨first, _, hpositive, hbefore⟩ := log_relation_leading S anchor c b L hb heq
  have hle : first ≤ j := le_of_not_gt (fun h => hj (hbefore j h))
  have hsmaller : ∀ᶠ q in atTop, S.scale q j ≤ S.scale q first := by
    rcases lt_or_eq_of_le hle with hlt | rfl
    · filter_upwards [(S.hierarchy first j hlt).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with q hq
      exact ((div_lt_iff₀ (S.positive q first)).mp hq).le.trans_eq (one_mul _)
    · exact Eventually.of_forall fun _ => le_rfl
  have haffine : Tendsto (fun q => Real.log (S.scale q anchor) /
      (c first * S.scale q first)) atTop (𝓝 1) := by
    simpa only [← heq] using Hilbert16.PackageProofs.BoundedBackgroundStability.affine_div_leading_limit
      (fun i q => S.scale q i) first (fun q => S.positive q first) (S.diverges first)
      (fun j hj => S.hierarchy first j hj) c hpositive.ne' hbefore b (eventually_abs_bound hb)
  refine ⟨2 / c first, div_pos (by norm_num) hpositive, ?_⟩
  filter_upwards [hsmaller, haffine.eventually
    (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with q hq ha
  have hlow := (lt_div_iff₀ (mul_pos hpositive (S.positive q first))).mp ha
  calc
    S.scale q j ≤ S.scale q first := hq
    _ ≤ (2 * Real.log (S.scale q anchor)) / c first :=
      (le_div_iff₀ hpositive).mpr (by nlinarith)
    _ = (2 / c first) * Real.log (S.scale q anchor) := by ring

/-- Enumerate a prescribed finite set of free nodes in their original order. -/
def signatureOfFreeSet {m : ℕ} (free : Finset (Fin m)) (c : Fin m → Fin m → ℝ)
    (htriangular : ∀ i j, j ≤ i → c i j = 0)
    (hleading : ∀ i, i ∉ free → ∃ j, i < j ∧ 0 < c i j ∧ ∀ l, l < j → c i l = 0) :
    FlagSignature m free.card where
  freeNode := free.orderEmbOfFin rfl
  coefficient := c
  triangular := htriangular
  leading := by simpa only [Finset.range_orderEmbOfFin, Finset.mem_coe] using hleading

@[simp] theorem signatureOfFreeSet_range {m : ℕ} (free : Finset (Fin m))
    (c : Fin m → Fin m → ℝ) (ht hl) :
    Set.range (signatureOfFreeSet free c ht hl).freeNode = (free : Set (Fin m)) :=
  Finset.range_orderEmbOfFin free rfl


end Hilbert16.PackageProofs.InsertLogarithm
