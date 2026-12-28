import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagContours.Buffered
import Hilbert16.FlagContours.Regime
/-! # A common vanishing modulus for the gap ratios of a family of paths -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint Hilbert16.FlagContours
open scoped Topology

/-- The gap ratio is bounded by an explicit constant on gaps of size at least one. -/
private theorem gapRatio_abs_le {C : ℝ} (hC : 0 ≤ C) (Pw : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    |gapRatio C Pw x| ≤ 2 + 8 * C * ((Pw + 1).factorial : ℝ) := by
  rw [abs_of_nonneg (gapRatio_nonneg (Pw := Pw) hC hx)]
  have hx0 : 0 ≤ x := by linarith
  have hplg : plg Pw x ≤ x ^ Pw := by
    unfold plg
    apply pow_le_pow_left₀ (by have := Real.log_nonneg hx; linarith)
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < x)
    linarith
  have hfac : (0 : ℝ) < ((Pw + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hexp := Real.pow_div_factorial_le_exp x hx0 (Pw + 1)
  rw [div_le_iff₀ hfac] at hexp
  have hpos := Real.exp_pos x
  have hkey : Real.exp (-x) * x ^ (Pw + 1) ≤ ((Pw + 1).factorial : ℝ) := by
    rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ hpos]
    linarith [mul_comm (Real.exp x) ((Pw + 1).factorial : ℝ)]
  have hE : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hE0 := Real.exp_pos (-x)
  have h1 : x * plg Pw x ≤ x ^ (Pw + 1) := by
    calc x * plg Pw x ≤ x * x ^ Pw := mul_le_mul_of_nonneg_left hplg hx0
      _ = x ^ (Pw + 1) := by ring
  have h2 : Real.exp (-x) * (x * plg Pw x) ≤ ((Pw + 1).factorial : ℝ) :=
    (mul_le_mul_of_nonneg_left h1 hE0.le).trans hkey
  have h3 : gapRatio C Pw x = 2 * Real.exp (-x) + 8 * C * (Real.exp (-x) * (x * plg Pw x)) := by
    unfold gapRatio; ring
  rw [h3]
  have h4 : 8 * C * (Real.exp (-x) * (x * plg Pw x)) ≤ 8 * C * ((Pw + 1).factorial : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  linarith

/-- A sum of gap ratios over the pairs `i < l` is at most the number of pairs times a common
bound on each ratio. -/
private theorem gapSum_le_card_mul {m k : ℕ} {F : FlagSignature m k} {C : ℝ} {Pw : ℕ}
    {P : FreePath F} {u δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i l : Fin m, i < l → |gapRatio C Pw (P.referenceLog i u - P.referenceLog l u)| ≤ δ) :
    gapSum C Pw P u ≤ ((Finset.univ : Finset (Fin m × Fin m)).card : ℝ) * δ := by
  have hs := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m × Fin m))
    (fun p : Fin m × Fin m => if p.1 < p.2 then
      |gapRatio C Pw (P.referenceLog p.1 u - P.referenceLog p.2 u)| else 0) δ
    (fun p _ => by
      show (if p.1 < p.2 then |gapRatio C Pw (P.referenceLog p.1 u - P.referenceLog p.2 u)|
        else 0) ≤ δ
      split_ifs with hp
      · exact h p.1 p.2 hp
      · exact hδ)
  rw [nsmul_eq_mul] at hs
  exact hs

/-- If the gaps of a family of paths are at least one beyond each member's start and are large
beyond a common time, uniformly over the members that have started, then one vanishing modulus
dominates the gap sums of all members beyond their starts.

Proof sketch. `gapRatio Cc Pw` is continuous on `[1, ∞)` and tends to `0` (`tendsto_gapRatio`),
hence bounded there by some `B ≥ 0` (eventually `≤ 1`; on the compact remainder by
`IsCompact.exists_bound_of_continuousOn`). So every `gapSum Cc Pw (P q) u` with `S q < u` is in
`[0, m² B]` (`gapSum_nonneg`; each summand is `|gapRatio …|` of a gap `≥ 1`, or `0`). Define
`value u := sSup ({x | ∃ q, S q < u ∧ x = gapSum Cc Pw (P q) u} ∪ {0})` (bounded above by `m² B`,
nonempty); `nonnegative` by `le_csSup` at `0`. `tends_zero`: given `η > 0`, pick `c ≥ 1` with
`|gapRatio Cc Pw x| ≤ η / (m² + 1)` for `x ≥ c`, then `U` from `hlarge c`; for `u ≥ U` every
element of the set is `≤ η` (`csSup_le`), so `0 ≤ value u ≤ η`. The bound is `le_csSup`. -/
theorem exists_commonGapModulus {m k : ℕ} {F : FlagSignature m k} (P : ℕ → FreePath F)
    (S : ℕ → ℝ) (Cc : ℝ) (Pw : ℕ) (hCc : 0 ≤ Cc)
    (hbase : ∀ q u, S q < u → ∀ i l : Fin m, i < l →
      1 ≤ (P q).referenceLog i u - (P q).referenceLog l u)
    (hlarge : ∀ c : ℝ, ∃ U : ℝ, ∀ q u, S q < u → U ≤ u → ∀ i l : Fin m, i < l →
      c ≤ (P q).referenceLog i u - (P q).referenceLog l u) :
    ∃ G : VanishingModulus, ∀ q u, S q < u → gapSum Cc Pw (P q) u ≤ G.value u := by
  have hB0 : (0 : ℝ) ≤ 2 + 8 * Cc * ((Pw + 1).factorial : ℝ) :=
    add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hCc) (Nat.cast_nonneg _))
  have hbound : ∀ q u, S q < u → gapSum Cc Pw (P q) u ≤
      ((Finset.univ : Finset (Fin m × Fin m)).card : ℝ) * (2 + 8 * Cc * ((Pw + 1).factorial : ℝ)) :=
    fun q u hq => gapSum_le_card_mul hB0 fun i l hil => gapRatio_abs_le hCc Pw (hbase q u hq i l hil)
  have hbdd : ∀ u : ℝ, BddAbove ({x | ∃ q, S q < u ∧ x = gapSum Cc Pw (P q) u} ∪ {0} : Set ℝ) := by
    intro u
    refine ⟨((Finset.univ : Finset (Fin m × Fin m)).card : ℝ) * (2 + 8 * Cc * ((Pw + 1).factorial : ℝ)), ?_⟩
    rintro x (⟨q, hq, rfl⟩ | rfl)
    · exact hbound q u hq
    · exact mul_nonneg (Nat.cast_nonneg _) hB0
  have hnn : ∀ u : ℝ, (0 : ℝ) ≤ sSup ({x | ∃ q, S q < u ∧ x = gapSum Cc Pw (P q) u} ∪ {0} : Set ℝ) :=
    fun u => le_csSup (hbdd u) (Set.mem_union_right _ (Set.mem_singleton (0 : ℝ)))
  have htend : Tendsto (fun u : ℝ => sSup ({x | ∃ q, S q < u ∧ x = gapSum Cc Pw (P q) u} ∪ {0} : Set ℝ))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have hcard : (0 : ℝ) ≤ ((Finset.univ : Finset (Fin m × Fin m)).card : ℝ) := Nat.cast_nonneg _
    have hδ : 0 < η / (((Finset.univ : Finset (Fin m × Fin m)).card : ℝ) + 1) :=
      div_pos hη (by linarith)
    obtain ⟨c0, hc0⟩ :=
      Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 (tendsto_gapRatio hCc Pw) _ hδ)
    obtain ⟨U, hU⟩ := hlarge c0
    filter_upwards [eventually_ge_atTop U] with u hu
    show dist (sSup ({x | ∃ q, S q < u ∧ x = gapSum Cc Pw (P q) u} ∪ {0} : Set ℝ)) 0 < η
    have hle : sSup ({x | ∃ q, S q < u ∧ x = gapSum Cc Pw (P q) u} ∪ {0} : Set ℝ) ≤
        ((Finset.univ : Finset (Fin m × Fin m)).card : ℝ) *
          (η / (((Finset.univ : Finset (Fin m × Fin m)).card : ℝ) + 1)) := by
      refine csSup_le ⟨0, Set.mem_union_right _ (Set.mem_singleton (0 : ℝ))⟩ ?_
      rintro x (⟨q, hq, rfl⟩ | rfl)
      · refine gapSum_le_card_mul hδ.le fun i l hil => ?_
        have h1 := hc0 _ (hU q u hq hu i l hil)
        rw [Real.dist_eq, sub_zero] at h1
        exact h1.le
      · exact mul_nonneg hcard hδ.le
    have hlt : ((Finset.univ : Finset (Fin m × Fin m)).card : ℝ) *
        (η / (((Finset.univ : Finset (Fin m × Fin m)).card : ℝ) + 1)) < η := by
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
      nlinarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn u)]
    linarith
  refine ⟨{ value := fun u : ℝ => sSup ({x | ∃ q, S q < u ∧ x = gapSum Cc Pw (P q) u} ∪ {0} : Set ℝ),
            nonnegative := hnn, tends_zero := htend }, ?_⟩
  intro q u hq
  exact le_csSup (hbdd u) (Set.mem_union_left _ ⟨q, hq, rfl⟩)

end Hilbert16.OneRateLayers.PathSupply
