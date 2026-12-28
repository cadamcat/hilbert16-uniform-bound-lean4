import Hilbert16.MixedLayers.SmallFactorialDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:345–358`.

Tuple.monotone_sort and Tuple.lt_card_le_iff_apply_le_of_monotone show that the sublevel set at the j-th sorted value has at least j+1 elements. Its cardinal is unchanged by the sorting permutation. Apply hcount and Nat.floor_le to obtain the displayed rank bound. Constants: zero-based sorted rank; the first value need only be nonnegative; no distinct-cost assumption. -/
theorem pairLower_sorted_rank {r : ℕ} (lam : ℝ) (hlam : 0 < lam)
    (ν : Fin (r + 1) → ℝ) (hν : ∀ j, 0 ≤ ν j)
    (hcount : ∀ t : ℝ, 0 ≤ t →
      (Finset.univ.filter (fun j => ν j ≤ t)).card ≤ ⌊2 * t / lam⌋₊ + 1) :
    ∀ j : Fin (r + 1), lam * (j : ℝ) / 2 ≤ ν (Tuple.sort ν j) := by
  intro j
  let t : ℝ := ν (Tuple.sort ν j)
  have ht : 0 ≤ t := hν (Tuple.sort ν j)
  have hsorted :
      Monotone (fun i : Fin (r + 1) => ν (Tuple.sort ν i)) :=
    Tuple.monotone_sort ν
  have hsorted_count :
      (j : ℕ) < (Finset.univ.filter
        (fun i : Fin (r + 1) => ν (Tuple.sort ν i) ≤ t)).card := by
    have h :=
      (Tuple.lt_card_le_iff_apply_le_of_monotone
        (j := j) (f := fun i : Fin (r + 1) => ν (Tuple.sort ν i)) (a := t) hsorted)
    exact h.mpr (by dsimp [t]; exact le_rfl)
  have hcard :
      (Finset.univ.filter
        (fun i : Fin (r + 1) => ν (Tuple.sort ν i) ≤ t)).card =
      (Finset.univ.filter (fun i : Fin (r + 1) => ν i ≤ t)).card := by
    apply Finset.card_equiv (Tuple.sort ν)
    intro i
    simp [Finset.mem_filter]
  have hjcount :
      (j : ℕ) < (Finset.univ.filter (fun i : Fin (r + 1) => ν i ≤ t)).card :=
    hcard ▸ hsorted_count
  have hcount' := hcount t ht
  have hjfloor : (j : ℕ) ≤ ⌊2 * t / lam⌋₊ := by omega
  have hquot_nonneg : 0 ≤ 2 * t / lam := by positivity
  have hfloor : (⌊2 * t / lam⌋₊ : ℝ) ≤ 2 * t / lam :=
    Nat.floor_le hquot_nonneg
  have hjreal : (j : ℝ) ≤ 2 * t / lam := by
    exact (Nat.cast_le.mpr hjfloor).trans hfloor
  have hjmul : (j : ℝ) * lam ≤ 2 * t :=
    (le_div_iff₀ hlam).mp hjreal
  change lam * (j : ℝ) / 2 ≤ t
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  nlinarith [hjmul]

end Hilbert16.MixedLayers
