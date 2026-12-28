import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
/-! # Interval bounds from interior derivative bounds -/

namespace Hilbert16.AdditiveA

open Set Filter
open scoped Topology

/- Proof sketch. (1) For `w ∈ Ioo q R`: `norm_image_sub_le_of_norm_deriv_le_segment'`
(`Mathlib/Analysis/Calculus/MeanValue.lean:326`) on `Icc w R` — derivatives within `Ici x` at
`x ∈ Ico w R ⊆ Ioo q R` from `hd`, continuity from `hf.mono` — gives
`‖f R - f w‖ ≤ G (R - w) ≤ G (R - q)` (`G ≥ 0` from `hb` at the midpoint); triangle inequality. At
`w = R` trivial (`G (R - q) ≥ 0`). At `w = q`: the bound holds on `Ioo q R`, which accumulates at `q`;
pass to the limit with `hf` continuous within `Icc q R` at `q` (`ContinuousWithinAt.closure_le`
or `le_of_tendsto` along `𝓝[>] q`). (2) Induction on `n`: put `R₀ = max` and `K = max` of the
two witnesses and use `hmono`; the pairs with `k = n + 1` are finitely many (`i ≤ n + 1`), handle them
by an inner induction or `Finset.sup'` over `Finset.range (n + 2)`. -/
/-- A function continuous on a compact interval with interior derivatives
bounded by `G` stays within `G` times the length of its value at the right
end; bounds for finitely many index pairs can be taken uniform. -/
theorem interval_and_pair_facts :
    (∀ {f f' : ℝ → ℂ} {q R G : ℝ}, q < R → ContinuousOn f (Icc q R) →
      (∀ w ∈ Ioo q R, HasDerivAt f (f' w) w) → (∀ w ∈ Ioo q R, ‖f' w‖ ≤ G) →
      ∀ w ∈ Icc q R, ‖f w‖ ≤ ‖f R‖ + G * (R - q)) ∧
    ∀ {n : ℕ} {P : ℕ → ℕ → ℝ → ℝ → Prop},
      (∀ i k R₀ R₁ K₀ K₁, R₀ ≤ R₁ → K₀ ≤ K₁ → P i k R₀ K₀ → P i k R₁ K₁) →
      (∀ i k, i ≤ k → k ≤ n → ∃ R₀ K, 0 ≤ K ∧ P i k R₀ K) →
      ∃ R₀ K, 0 ≤ K ∧ ∀ i k, i ≤ k → k ≤ n → P i k R₀ K := by
  constructor
  · intro f f' q R G hq hf hder hbound
    have hG : 0 ≤ G := by
      let m : ℝ := (q + R) / 2
      have hqm : q < m := by dsimp [m]; linarith
      have hmR : m < R := by dsimp [m]; linarith
      exact (norm_nonneg (f' m)).trans (hbound m ⟨hqm, hmR⟩)
    have hInterior : ∀ w ∈ Ioo q R, ‖f w‖ ≤ ‖f R‖ + G * (R - q) := by
      intro w hw
      have hfSub : ContinuousOn f (Icc w R) :=
        hf.mono (Icc_subset_Icc hw.1.le le_rfl)
      have hderivRight : ∀ x ∈ Ico w R,
          HasDerivWithinAt f (f' x) (Ici x) x := by
        intro x hx
        have hx' : x ∈ Ioo q R := ⟨lt_of_lt_of_le hw.1 hx.1, hx.2⟩
        exact (hder x hx').hasDerivWithinAt
      have hboundRight : ∀ x ∈ Ico w R, ‖f' x‖ ≤ G := by
        intro x hx
        exact hbound x ⟨lt_of_lt_of_le hw.1 hx.1, hx.2⟩
      have hseg := norm_image_sub_le_of_norm_deriv_right_le_segment
        (a := w) (b := R) hfSub hderivRight hboundRight
      have hRw := hseg R (right_mem_Icc.2 hw.2.le)
      calc
        ‖f w‖ = ‖(f w - f R) + f R‖ := by rw [sub_add_cancel]
        _ ≤ ‖f w - f R‖ + ‖f R‖ := norm_add_le _ _
        _ = ‖f R - f w‖ + ‖f R‖ := by rw [norm_sub_rev]
        _ ≤ G * (R - w) + ‖f R‖ := add_le_add hRw le_rfl
        _ ≤ G * (R - q) + ‖f R‖ := by
          have hlen : R - w ≤ R - q := by linarith [hw.1]
          have hmul := mul_le_mul_of_nonneg_left hlen hG
          linarith
        _ = ‖f R‖ + G * (R - q) := by rw [add_comm]
    intro w hw
    by_cases hwq : w = q
    · subst w
      have hqIcc : q ∈ Icc q R := ⟨le_rfl, hq.le⟩
      have hqClosure : q ∈ closure (Ioo q R) := by
        rw [closure_Ioo hq.ne]
        exact ⟨le_rfl, hq.le⟩
      have hnorm : ContinuousWithinAt (fun x => ‖f x‖) (Ioo q R) q :=
        (hf.continuousWithinAt hqIcc).norm.mono Ioo_subset_Icc_self
      exact ContinuousWithinAt.closure_le hqClosure hnorm continuousWithinAt_const
        (fun x hx => hInterior x hx)
    · by_cases hwR : w = R
      · subst w
        exact le_add_of_nonneg_right (mul_nonneg hG (sub_nonneg.mpr hq.le))
      · have hwInterior : w ∈ Ioo q R :=
          ⟨lt_of_le_of_ne hw.1 (Ne.symm hwq), lt_of_le_of_ne hw.2 hwR⟩
        exact hInterior w hwInterior
  · intro n
    induction n with
    | zero =>
        intro P hmono hpair
        obtain ⟨R, K, hK, h00⟩ := hpair 0 0 (by omega) (by omega)
        refine ⟨R, K, hK, ?_⟩
        intro i k hik hk
        have hk0 : k = 0 := by omega
        have hi0 : i = 0 := by omega
        subst i
        subst k
        exact h00
    | succ n ih =>
        intro P hmono hpair
        have hpairOld : ∀ i k, i ≤ k → k ≤ n → ∃ R K, 0 ≤ K ∧ P i k R K := by
          intro i k hik hk
          exact hpair i k hik (by omega)
        obtain ⟨R₁, K₁, hK₁, hOld⟩ := ih hmono hpairOld
        have hcolumn : ∀ i, i ≤ n + 1 →
            ∃ R K, 0 ≤ K ∧ ∀ j, j ≤ i → P j (n + 1) R K := by
          intro i
          induction i with
          | zero =>
              intro hi
              obtain ⟨R, K, hK, h⟩ := hpair 0 (n + 1) (by omega) (by omega)
              refine ⟨R, K, hK, ?_⟩
              intro j hj
              have hj0 : j = 0 := by omega
              subst j
              exact h
          | succ i ihColumn =>
              intro hi
              obtain ⟨R₁', K₁', hK₁', h₁⟩ := ihColumn (by omega)
              obtain ⟨R₂', K₂', hK₂', h₂⟩ :=
                hpair (i + 1) (n + 1) (by omega) (by omega)
              refine ⟨max R₁' R₂', max K₁' K₂',
                le_trans hK₁' (le_max_left _ _), ?_⟩
              intro j hj
              by_cases hji : j ≤ i
              · exact hmono j (n + 1) R₁' (max R₁' R₂') K₁' (max K₁' K₂')
                  (le_max_left _ _) (le_max_left _ _) (h₁ j hji)
              · have hjEq : j = i + 1 := by omega
                subst j
                exact hmono (i + 1) (n + 1) R₂' (max R₁' R₂') K₂' (max K₁' K₂')
                  (le_max_right _ _) (le_max_right _ _) h₂
        obtain ⟨R₂, K₂, hK₂, hNew⟩ := hcolumn (n + 1) le_rfl
        refine ⟨max R₁ R₂, max K₁ K₂, le_trans hK₁ (le_max_left _ _), ?_⟩
        intro i k hik hk
        by_cases hkOld : k ≤ n
        · exact hmono i k R₁ (max R₁ R₂) K₁ (max K₁ K₂)
            (le_max_left _ _) (le_max_left _ _) (hOld i k hik hkOld)
        · have hkEq : k = n + 1 := by omega
          subst k
          exact hmono i (n + 1) R₂ (max R₁ R₂) K₂ (max K₁ K₂)
            (le_max_right _ _) (le_max_right _ _) (hNew i hik)

end Hilbert16.AdditiveA
