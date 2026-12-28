import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
/-!
A continuous real slice whose zeros all cross downwards has a unique
zero and the prescribed sign on either side. Negative derivatives are
needed only at zeros, rather than throughout the slice.
Source: §3, lines 413–433.
-/

open Set Filter
open scoped Topology

namespace Hilbert16.Separation

/-- A negative derivative at a zero gives positive and negative germs
on its left and right, respectively. -/
theorem zero_crossing_of_hasDerivAt_neg {f : ℝ → ℝ} {r d : ℝ}
    (hf : HasDerivAt f d r) (hd : d < 0) (hr : f r = 0) :
    (∀ᶠ t in 𝓝[<] r, 0 < f t) ∧ (∀ᶠ t in 𝓝[>] r, f t < 0) := by
  obtain ⟨hleft, hright⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hf
  constructor
  · filter_upwards [hleft.eventually (gt_mem_nhds hd), self_mem_nhdsWithin] with t ht htr
    change t < r at htr
    rw [slope_def_field, hr, sub_zero] at ht
    rcases div_neg_iff.mp ht with h | h
    · exact h.1
    · linarith [h.2]
  · filter_upwards [hright.eventually (gt_mem_nhds hd), self_mem_nhdsWithin] with t ht hrt
    change r < t at hrt
    rw [slope_def_field, hr, sub_zero] at ht
    rcases div_neg_iff.mp ht with h | h
    · linarith [h.2]
    · exact h.1

private theorem not_negative_before_positive {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) (ha : f a < 0) (hb : 0 < f b)
    (hcross : ∀ r ∈ Icc a b, f r = 0 → ∀ᶠ t in 𝓝[<] r, 0 < f t) : False := by
  let Z : Set ℝ := Icc a b ∩ f ⁻¹' {0}
  have hcompact : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab.le hf ⟨ha.le, hb.le⟩
  have hnonempty : Z.Nonempty := ⟨x, hx, by simpa only [mem_preimage, mem_singleton_iff] using hfx⟩
  obtain ⟨r, hr⟩ := hcompact.exists_isLeast hnonempty
  have hmem : r ∈ Icc a b := hr.1.1
  have hzero : f r = 0 := hr.1.2
  have har : a < r := by
    by_contra h
    have heq : r = a := le_antisymm (le_of_not_gt h) hmem.1
    rw [heq] at hzero
    linarith
  obtain ⟨t, htpositive, ht⟩ := ((hcross r hmem hzero).and (Ioo_mem_nhdsLT har)).exists
  have hcontinuous : ContinuousOn f (Icc a t) :=
    hf.mono (Icc_subset_Icc le_rfl (ht.2.le.trans hmem.2))
  obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc ht.1.le hcontinuous ⟨ha.le, htpositive.le⟩
  have hwZ : w ∈ Z := ⟨⟨hw.1, hw.2.trans (ht.2.le.trans hmem.2)⟩, hfw⟩
  have hleast := hr.2 hwZ
  linarith [hw.2, ht.2]

/-- If every zero crosses downwards, two zeros in the same interval
must agree. Only continuity and the local sign germs are required. -/
theorem zero_eq_of_downward_crossings {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Ioo a b))
    (hcross : ∀ r ∈ Ioo a b, f r = 0 →
      (∀ᶠ t in 𝓝[<] r, 0 < f t) ∧ (∀ᶠ t in 𝓝[>] r, f t < 0))
    {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (hfx : f x = 0) (hfy : f y = 0) : x = y := by
  have hnot (x y : ℝ) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
      (hfx : f x = 0) (hfy : f y = 0) (hxy : x < y) : False := by
    obtain ⟨t, htnegative, ht⟩ := ((hcross x hx hfx).2.and (Ioo_mem_nhdsGT hxy)).exists
    obtain ⟨w, hwpositive, hw⟩ := ((hcross y hy hfy).1.and (Ioo_mem_nhdsLT ht.2)).exists
    have hsubset : Icc t w ⊆ Ioo a b := fun z hz =>
      ⟨hx.1.trans (ht.1.trans_le hz.1), hz.2.trans_lt (hw.2.trans hy.2)⟩
    exact not_negative_before_positive hw.1 (hf.mono hsubset) htnegative hwpositive
      (fun r hr hz => (hcross r (hsubset hr) hz).1)
  rcases lt_trichotomy x y with h | h | h
  · exact (hnot x y hx hy hfx hfy h).elim
  · exact h
  · exact (hnot y x hy hx hfy hfx h).elim

/-- A single downward zero orders the signs of the entire interval
when all other zeros would also cross downwards. -/
theorem zero_signs_of_downward_crossings {f : ℝ → ℝ} {a b r : ℝ}
    (hf : ContinuousOn f (Ioo a b))
    (hcross : ∀ x ∈ Ioo a b, f x = 0 →
      (∀ᶠ t in 𝓝[<] x, 0 < f t) ∧ (∀ᶠ t in 𝓝[>] x, f t < 0))
    (hr : r ∈ Ioo a b) (hfr : f r = 0) :
    ∀ v ∈ Ioo a b,
      (f v = 0 ↔ v = r) ∧ (0 < f v ↔ v < r) ∧ (f v < 0 ↔ r < v) := by
  intro v hv
  have hzero : f v = 0 ↔ v = r :=
    ⟨fun h => zero_eq_of_downward_crossings hf hcross hv hr h hfr, fun h => h ▸ hfr⟩
  have hpos (hvr : v < r) : 0 < f v := by
    have hne : f v ≠ 0 := fun h => (ne_of_lt hvr) (hzero.mp h)
    by_contra h
    have hnegative : f v < 0 := lt_of_le_of_ne (le_of_not_gt h) hne
    obtain ⟨t, htpositive, ht⟩ := ((hcross r hr hfr).1.and (Ioo_mem_nhdsLT hvr)).exists
    have hsubset : Icc v t ⊆ Ioo a b := fun z hz =>
      ⟨hv.1.trans_le hz.1, hz.2.trans_lt (ht.2.trans hr.2)⟩
    exact not_negative_before_positive ht.1 (hf.mono hsubset) hnegative htpositive
      (fun x hx hz => (hcross x (hsubset hx) hz).1)
  have hneg (hrv : r < v) : f v < 0 := by
    have hne : f v ≠ 0 := fun h => (ne_of_gt hrv) (hzero.mp h)
    by_contra h
    have hpositive : 0 < f v := lt_of_le_of_ne (le_of_not_gt h) hne.symm
    obtain ⟨t, htnegative, ht⟩ := ((hcross r hr hfr).2.and (Ioo_mem_nhdsGT hrv)).exists
    have hsubset : Icc t v ⊆ Ioo a b := fun z hz =>
      ⟨hr.1.trans (ht.1.trans_le hz.1), hz.2.trans_lt hv.2⟩
    exact not_negative_before_positive ht.2 (hf.mono hsubset) htnegative hpositive
      (fun x hx hz => (hcross x (hsubset hx) hz).1)
  refine ⟨hzero, ⟨?_, hpos⟩, ⟨?_, hneg⟩⟩
  · intro hpositive
    by_contra h
    rcases (le_of_not_gt h).eq_or_lt with heq | hlt
    · rw [← heq, hfr] at hpositive
      exact (lt_irrefl _ hpositive)
    · linarith [hneg hlt]
  · intro hnegative
    by_contra h
    rcases (le_of_not_gt h).eq_or_lt with heq | hlt
    · rw [heq, hfr] at hnegative
      exact (lt_irrefl _ hnegative)
    · linarith [hpos hlt]

/-- Negative derivatives solely at zeros give uniqueness and both global
sign comparisons; no derivative hypothesis away from zeros is imposed. -/
theorem zero_signs_of_negative_deriv_at_zeros {f : ℝ → ℝ} {a b r : ℝ}
    (hf : ContinuousOn f (Ioo a b))
    (hderivative : ∀ x ∈ Ioo a b, f x = 0 → ∃ d : ℝ, d < 0 ∧ HasDerivAt f d x)
    (hr : r ∈ Ioo a b) (hfr : f r = 0) :
    ∀ v ∈ Ioo a b,
      (f v = 0 ↔ v = r) ∧ (0 < f v ↔ v < r) ∧ (f v < 0 ↔ r < v) := by
  apply zero_signs_of_downward_crossings hf ?_ hr hfr
  intro x hx hz
  obtain ⟨d, hd, hfd⟩ := hderivative x hx hz
  exact zero_crossing_of_hasDerivAt_neg hfd hd hz

end Hilbert16.Separation

#print axioms Hilbert16.Separation.zero_crossing_of_hasDerivAt_neg
#print axioms Hilbert16.Separation.zero_eq_of_downward_crossings
#print axioms Hilbert16.Separation.zero_signs_of_downward_crossings
#print axioms Hilbert16.Separation.zero_signs_of_negative_deriv_at_zeros
