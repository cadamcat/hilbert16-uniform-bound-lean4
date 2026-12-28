import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSupport
/-!
# Facts on the dyadic partition of unity
-/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. For `t > 0` put `u := logb 2 t`. Only `p` with `|u - p| < 1` contribute (previous lemma), a finite set
(`Set.Finite` of integers in an interval), so the finsum is a finite sum; on it, `binBump (u - p) = s (u - p + 1) - s (u - p)`
telescopes over the integers `p` from `⌊u⌋ - 1` to `⌈u⌉ + 1` to `s (u - (⌊u⌋ - 1) + 1) - s (u - ⌈u⌉ - 1) = 1 - 0`
(`one_of_one_le`, `zero_of_nonpos`; `finsum_eq_sum_of_support_subset`, `Finset.sum_range_sub`). -/
/-- The bin weights form a partition of unity on `(0, ∞)`.
Source: `08-mixed.tex:1138–1225`; smooth partitions: `:1216–1222`. -/
theorem finsum_binWeight {t : ℝ} (ht : 0 < t) : ∑ᶠ p : ℤ, binWeight p t = 1 := by
  classical
  let u : ℝ := Real.logb 2 t
  let m : ℤ := ⌊u⌋
  have hmle : (m : ℝ) ≤ u := by
    exact Int.floor_le u
  have hult : u < (m : ℝ) + 1 := by
    exact Int.lt_floor_add_one u
  have hsupport :
      Function.support (fun p : ℤ => binWeight p t) ⊆
        ({m - 1, m, m + 1} : Finset ℤ) := by
    intro p hp
    simp only [Function.mem_support] at hp
    by_contra hpnot
    have hcases : p ≤ m - 2 ∨ m + 2 ≤ p := by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hpnot
      omega
    rcases hcases with hpbelow | hpabove
    · have hpcast : (p : ℝ) ≤ (m : ℝ) - 2 := by
        exact_mod_cast hpbelow
      have harg : 1 ≤ u - (p : ℝ) := by
        linarith
      have hz : binWeight p t = 0 := by
        change binBump (u - (p : ℝ)) = 0
        simp only [binBump]
        rw [Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.one_of_one_le harg]
        ring
      exact hp hz
    · have hpcast : (m : ℝ) + 2 ≤ (p : ℝ) := by
        exact_mod_cast hpabove
      have harg : u - (p : ℝ) + 1 ≤ 0 := by
        linarith
      have hz : binWeight p t = 0 := by
        change binBump (u - (p : ℝ)) = 0
        simp only [binBump]
        rw [Real.smoothTransition.zero_of_nonpos harg,
          Real.smoothTransition.zero_of_nonpos (by linarith)]
        ring
      exact hp hz
  rw [finsum_eq_sum_of_support_subset _ hsupport]
  rw [Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega),
    Finset.sum_insert (by simp),
    Finset.sum_singleton]
  simp only [binWeight, binBump]
  push_cast
  ring_nf
  have hzero : Real.smoothTransition (u - (m : ℝ) - 1) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    linarith
  have hone' : Real.smoothTransition (u - (m : ℝ) + 2) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    linarith
  have hzero' :
      Real.smoothTransition (-1 + Real.logb 2 t - (m : ℝ)) = 0 := by
    convert hzero using 1 <;> dsimp [u] <;> ring_nf
  have hone'' :
      Real.smoothTransition (2 + Real.logb 2 t - (m : ℝ)) = 1 := by
    convert hone' using 1 <;> dsimp [u] <;> ring_nf
  simp_rw [hone'', hzero']
  ring


end Hilbert16.MixedLayers
