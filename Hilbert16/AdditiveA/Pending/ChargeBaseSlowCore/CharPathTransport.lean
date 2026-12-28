import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.NeighborTransport
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.CharPathDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.SegmentLogTransport
/-! # Transport along a characteristic path -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private lemma charPath_lower_bound_le {m ℓ Z : ℝ} (hm0 : 0 ≤ m) (hm : m / 3 ≤ Z) (hℓ : ℓ / 24 ≤ Z) :
    (1 / 48 : ℝ) * (m + ℓ) ≤ Z := by
  have : 0 ≤ Z := by linarith
  linarith

private lemma charPathPoint_scale (P : Fin 5 → ℂ) (k : Fin 4) (s t : ℝ) :
    P k.castSucc + (t : ℂ) * (charPathPoint P k s - P k.castSucc) = charPathPoint P k (t * s) := by
  dsimp [charPathPoint]
  push_cast
  ring

private lemma norm_charPathPoint_sub (P : Fin 5 → ℂ) (k : Fin 4) {s : ℝ} (hs : 0 ≤ s) :
    ‖charPathPoint P k s - P k.castSucc‖ = s * ‖P k.succ - P k.castSucc‖ := by
  have he : charPathPoint P k s - P k.castSucc = (s : ℂ) * (P k.succ - P k.castSucc) := by
    dsimp [charPathPoint]; ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]

private lemma charPathLength_scale (P : Fin 5 → ℂ) (k : Fin 4) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    (∑ j : Fin 4, if j < k then ‖P j.succ - P j.castSucc‖ else 0) +
      t * ‖charPathPoint P k s - P k.castSucc‖ = charPathLength P k (t * s) := by
  rw [norm_charPathPoint_sub P k hs, charPathLength]
  ring

private lemma charPath_segment_transport {μ μ' : ℂ → ℂ} {C : ℝ} {V : Set ℂ} (hC : 0 ≤ C)
    (hμ : ∀ ζ ∈ V, HasDerivAt μ (μ' ζ) ζ) {P : Fin 5 → ℂ} {m : ℝ} (hm : 0 < m)
    (hV : ∀ (k : Fin 4) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ((k : ℕ) < 3 ∨ s < 1) → charPathPoint P k s ∈ V)
    (hlow : ∀ (k : Fin 4) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      m / 3 ≤ ‖charPathPoint P k s‖ ∧ charPathLength P k s / 24 ≤ ‖charPathPoint P k s‖)
    (k : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hks : (k : ℕ) < 3 ∨ s < 1) :
    PathTransport μ μ' C V (P k.castSucc) (charPathPoint P k s)
      (Real.exp (96 * C) *
        ((m + charPathLength P k s) /
          (m + ∑ j : Fin 4, if j < k then ‖P j.succ - P j.castSucc‖ else 0)) ^ (96 * C)) := by
  let ℓ₀ := ∑ j : Fin 4, if j < k then ‖P j.succ - P j.castSucc‖ else 0
  have hℓ₀ : 0 ≤ ℓ₀ := Finset.sum_nonneg (fun j _ => by split_ifs <;> positivity)
  have hc₀ : (0 : ℝ) < 1 / 48 := by norm_num
  have hC_div : 2 * C / (1 / 48 : ℝ) = 96 * C := by ring
  have hs1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hV_seg : ∀ t ∈ Icc (0 : ℝ) 1, P k.castSucc + (t : ℂ) * (charPathPoint P k s - P k.castSucc) ∈ V := by
    intro t ht
    rw [charPathPoint_scale]
    refine hV k (t * s) ⟨mul_nonneg ht.1 hs.1, ?_⟩ ?_
    · calc t * s ≤ 1 * 1 := mul_le_mul ht.2 hs.2 hs.1 zero_le_one
        _ = 1 := one_mul 1
    · rcases hks with hk | hs_lt
      · exact Or.inl hk
      · right
        by_cases ht0 : t = 0
        · simp [ht0]
        · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          calc t * s ≤ 1 * s := mul_le_mul_of_nonneg_right ht.2 hs.1
            _ = s := one_mul s
            _ < 1 := hs_lt
  have hlow_seg : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 / 48 : ℝ) * (m + ℓ₀ + t * ‖charPathPoint P k s - P k.castSucc‖) ≤
        ‖P k.castSucc + (t : ℂ) * (charPathPoint P k s - P k.castSucc)‖ := by
    intro t ht
    rw [charPathPoint_scale]
    have hlen : ℓ₀ + t * ‖charPathPoint P k s - P k.castSucc‖ = charPathLength P k (t * s) :=
      charPathLength_scale P k hs.1 t
    have heq : m + ℓ₀ + t * ‖charPathPoint P k s - P k.castSucc‖ = m + charPathLength P k (t * s) := by
      linarith [hlen]
    rw [heq]
    have hts : t * s ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1 hs.1, by
      calc t * s ≤ 1 * 1 := mul_le_mul ht.2 hs.2 hs.1 zero_le_one
        _ = 1 := one_mul 1⟩
    obtain ⟨hm_le, hℓ_le⟩ := hlow k (t * s) hts
    exact charPath_lower_bound_le hm.le hm_le hℓ_le
  have htrans := pathTransport_segment_log hC hμ hm hℓ₀ hc₀ hV_seg hlow_seg (s₀ := 1) hs1
  have hpt_eq : P k.castSucc + ((1 : ℝ) : ℂ) * (charPathPoint P k s - P k.castSucc) = charPathPoint P k s := by
    push_cast; ring
  have hlen_eq : ℓ₀ + (1 : ℝ) * ‖charPathPoint P k s - P k.castSucc‖ = charPathLength P k s := by
    have h1 := charPathLength_scale P k hs.1 1
    simpa using h1
  have heq2 : m + ℓ₀ + (1 : ℝ) * ‖charPathPoint P k s - P k.castSucc‖ = m + charPathLength P k s := by
    linarith [hlen_eq]
  rw [hC_div, hpt_eq, heq2] at htrans
  exact htrans

private lemma telescoping_step {A B C' p : ℝ} (hA : 0 < A) (hB : 0 < B) (hC' : 0 ≤ C') :
    (A / B) ^ p * (C' / A) ^ p = (C' / B) ^ p := by
  rw [← Real.mul_rpow (div_nonneg hA.le hB.le) (div_nonneg hC' hA.le)]
  have : A / B * (C' / A) = C' / B := by
    rw [div_mul_div_comm, mul_comm A C', mul_div_mul_right C' B hA.ne']
  rw [this]

private lemma add_div_self_left {a b : ℝ} (ha : a ≠ 0) : (a + b) / a = 1 + b / a := by
  rw [add_div, div_self ha]

private lemma sum_Fin4_lt_zero (P : Fin 5 → ℂ) :
    (∑ j : Fin 4, if j < (0 : Fin 4) then ‖P j.succ - P j.castSucc‖ else 0) = 0 := by
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have : ¬(j < (0 : Fin 4)) := by intro h; omega
  simp [this]

private lemma sum_Fin4_lt_one (P : Fin 5 → ℂ) :
    (∑ j : Fin 4, if j < (1 : Fin 4) then ‖P j.succ - P j.castSucc‖ else 0) =
      ‖P (0 : Fin 4).succ - P (0 : Fin 4).castSucc‖ := by
  rw [Fin.sum_univ_four]
  have h0 : (0 : Fin 4) < (1 : Fin 4) := by decide
  have h2 : ¬((2 : Fin 4) < (1 : Fin 4)) := by decide
  have h3 : ¬((3 : Fin 4) < (1 : Fin 4)) := by decide
  simp [h0, h2, h3]

private lemma sum_Fin4_lt_two (P : Fin 5 → ℂ) :
    (∑ j : Fin 4, if j < (2 : Fin 4) then ‖P j.succ - P j.castSucc‖ else 0) =
      ‖P (0 : Fin 4).succ - P (0 : Fin 4).castSucc‖ + ‖P (1 : Fin 4).succ - P (1 : Fin 4).castSucc‖ := by
  rw [Fin.sum_univ_four]
  have h0 : (0 : Fin 4) < (2 : Fin 4) := by decide
  have h1 : (1 : Fin 4) < (2 : Fin 4) := by decide
  have h3 : ¬((3 : Fin 4) < (2 : Fin 4)) := by decide
  simp [h0, h1, h3]

private lemma sum_Fin4_lt_three (P : Fin 5 → ℂ) :
    (∑ j : Fin 4, if j < (3 : Fin 4) then ‖P j.succ - P j.castSucc‖ else 0) =
      ‖P (0 : Fin 4).succ - P (0 : Fin 4).castSucc‖ + ‖P (1 : Fin 4).succ - P (1 : Fin 4).castSucc‖ +
        ‖P (2 : Fin 4).succ - P (2 : Fin 4).castSucc‖ := by
  rw [Fin.sum_univ_four]
  have h0 : (0 : Fin 4) < (3 : Fin 4) := by decide
  have h1 : (1 : Fin 4) < (3 : Fin 4) := by decide
  have h2 : (2 : Fin 4) < (3 : Fin 4) := by decide
  simp [h0, h1, h2]

private lemma charPathPoint_one (P : Fin 5 → ℂ) (k : Fin 4) :
    charPathPoint P k 1 = P k.succ := by
  dsimp [charPathPoint]
  ring

private lemma charPathLength_one (P : Fin 5 → ℂ) (k : Fin 4) :
    charPathLength P k 1 = (∑ j : Fin 4, if j < k then ‖P j.succ - P j.castSucc‖ else 0) +
      ‖P k.succ - P k.castSucc‖ := by
  dsimp [charPathLength]
  ring

private lemma transport_trans_telescope {μ μ' : ℂ → ℂ} {C : ℝ} {V : Set ℂ} {x y z : ℂ}
    {E₁ E₂ E₃ A B C' p : ℝ}
    (hE : E₁ * E₂ ≤ E₃) (hA : 0 < A) (hB : 0 < B) (hC' : 0 ≤ C')
    (h₁ : PathTransport μ μ' C V x y (E₁ * (A / B) ^ p))
    (h₂ : PathTransport μ μ' C V y z (E₂ * (C' / A) ^ p)) :
    PathTransport μ μ' C V x z (E₃ * (C' / B) ^ p) := by
  have htrans := PathTransport.trans h₁ h₂
  have heq : (E₁ * (A / B) ^ p) * (E₂ * (C' / A) ^ p) = (E₁ * E₂) * (C' / B) ^ p := by
    calc (E₁ * (A / B) ^ p) * (E₂ * (C' / A) ^ p) = (E₁ * E₂) * ((A / B) ^ p * (C' / A) ^ p) := by ring
      _ = (E₁ * E₂) * (C' / B) ^ p := by rw [telescoping_step hA hB hC']
  rw [heq] at htrans
  refine PathTransport.mono htrans ?_
  exact mul_le_mul_of_nonneg_right hE (Real.rpow_nonneg (div_nonneg hC' hB.le) _)

private lemma charPathLength_nonneg (P : Fin 5 → ℂ) (k : Fin 4) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ charPathLength P k s := by
  dsimp [charPathLength]
  refine add_nonneg (Finset.sum_nonneg (fun j _ => by split_ifs <;> positivity)) ?_
  exact mul_nonneg hs (norm_nonneg _)

/-- Along a polygonal path of four segments in `V` whose points stay at modulus `≥ max (m/3, ℓ/24)` (`ℓ` the arc length), the transport
from the starting point to every point has loss at most `e^{8 C k'} (1 + ℓ/m)^{96 C}`, `k'` the number of segments passed.
Proof sketch: `max (m/3, ℓ/24) ≥ (m + ℓ)/48`, so each segment satisfies the hypothesis of `pathTransport_segment_log` with `c₀ = 1/48`,
`ℓ₀ = ` the length before it; chain the segments with `PathTransport.trans` (the powers telescope:
`∏ ((m + ℓ_{j+1})/(m + ℓ_j))^{96 C} = ((m + ℓ)/m)^{96 C}`) and bound the four exponential factors by `e^{4 · 96 C}`. For the last segment only `s < 1` is used: apply `pathTransport_segment_log` to the segment from `P 3` to
`charPathPoint P 3 s` (inside `V`). Degenerate
segments (`P j = P (j+1)`) are trivial (`PathTransport.refl`). Source: `06-additive.tex:696–726`. -/
theorem charPath_transport {μ μ' : ℂ → ℂ} {C : ℝ} {V : Set ℂ} (hC : 0 ≤ C)
    (hμ : ∀ ζ ∈ V, HasDerivAt μ (μ' ζ) ζ) {P : Fin 5 → ℂ} {m : ℝ} (hm : 0 < m)
    (hV : ∀ (k : Fin 4) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ((k : ℕ) < 3 ∨ s < 1) → charPathPoint P k s ∈ V)
    (hlow : ∀ (k : Fin 4) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      m / 3 ≤ ‖charPathPoint P k s‖ ∧ charPathLength P k s / 24 ≤ ‖charPathPoint P k s‖)
    (k : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hks : (k : ℕ) < 3 ∨ s < 1) :
    PathTransport μ μ' C V (P 0) (charPathPoint P k s)
      (Real.exp (400 * C) * (1 + charPathLength P k s / m) ^ (96 * C)) := by
  let S : Fin 4 → ℝ := fun j => ∑ i : Fin 4, if i < j then ‖P i.succ - P i.castSucc‖ else 0
  have hS0 : S 0 = 0 := sum_Fin4_lt_zero P
  have hS1 : S 1 = ‖P (0 : Fin 4).succ - P (0 : Fin 4).castSucc‖ := sum_Fin4_lt_one P
  have hS2 : S 2 = ‖P (0 : Fin 4).succ - P (0 : Fin 4).castSucc‖ + ‖P (1 : Fin 4).succ - P (1 : Fin 4).castSucc‖ := sum_Fin4_lt_two P
  have hS3 : S 3 = ‖P (0 : Fin 4).succ - P (0 : Fin 4).castSucc‖ + ‖P (1 : Fin 4).succ - P (1 : Fin 4).castSucc‖ +
      ‖P (2 : Fin 4).succ - P (2 : Fin 4).castSucc‖ := sum_Fin4_lt_three P
  have hmS1 : 0 < m + S 1 := by rw [hS1]; positivity
  have hmS2 : 0 < m + S 2 := by rw [hS2]; positivity
  have hmS3 : 0 < m + S 3 := by rw [hS3]; positivity
  have hmC' : 0 ≤ m + charPathLength P k s := by linarith [hm, charPathLength_nonneg P k hs.1]
  have hs1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlen01 : charPathLength P 0 1 = S 1 := by rw [charPathLength_one, sum_Fin4_lt_zero, zero_add, ← hS1]
  have hpt01 : charPathPoint P 0 1 = P 1 := charPathPoint_one P 0
  have hseg0 := charPath_segment_transport hC hμ hm hV hlow 0 hs1_mem (Or.inl (by norm_num))
  have htrans0 : PathTransport μ μ' C V (P 0) (P 1) (Real.exp (96 * C) * ((m + S 1) / m) ^ (96 * C)) := by
    have h := hseg0
    change PathTransport μ μ' C V (P 0) (charPathPoint P 0 1) (Real.exp (96 * C) * ((m + charPathLength P 0 1) / (m + S 0)) ^ (96 * C)) at h
    rw [hpt01, hlen01, hS0, add_zero] at h
    exact h
  have hlen11 : charPathLength P 1 1 = S 2 := by rw [charPathLength_one, sum_Fin4_lt_one, ← hS2]
  have hpt11 : charPathPoint P 1 1 = P 2 := charPathPoint_one P 1
  have hseg1 := charPath_segment_transport hC hμ hm hV hlow 1 hs1_mem (Or.inl (by norm_num))
  have htrans1 : PathTransport μ μ' C V (P 1) (P 2) (Real.exp (96 * C) * ((m + S 2) / (m + S 1)) ^ (96 * C)) := by
    have h := hseg1
    change PathTransport μ μ' C V (P 1) (charPathPoint P 1 1) (Real.exp (96 * C) * ((m + charPathLength P 1 1) / (m + S 1)) ^ (96 * C)) at h
    rw [hpt11, hlen11] at h
    exact h
  have htrans01 : PathTransport μ μ' C V (P 0) (P 2) (Real.exp (192 * C) * ((m + S 2) / m) ^ (96 * C)) := by
    refine transport_trans_telescope (E₃ := Real.exp (192 * C)) ?_ hmS1 hm (by linarith [hm, hmS2]) htrans0 htrans1
    rw [← Real.exp_add]
    have : 96 * C + 96 * C = 192 * C := by ring
    rw [this]
  have hlen21 : charPathLength P 2 1 = S 3 := by rw [charPathLength_one, sum_Fin4_lt_two, ← hS3]
  have hpt21 : charPathPoint P 2 1 = P 3 := charPathPoint_one P 2
  have hseg2 := charPath_segment_transport hC hμ hm hV hlow 2 hs1_mem (Or.inl (by norm_num))
  have htrans2 : PathTransport μ μ' C V (P 2) (P 3) (Real.exp (96 * C) * ((m + S 3) / (m + S 2)) ^ (96 * C)) := by
    have h := hseg2
    change PathTransport μ μ' C V (P 2) (charPathPoint P 2 1) (Real.exp (96 * C) * ((m + charPathLength P 2 1) / (m + S 2)) ^ (96 * C)) at h
    rw [hpt21, hlen21] at h
    exact h
  have htrans02 : PathTransport μ μ' C V (P 0) (P 3) (Real.exp (288 * C) * ((m + S 3) / m) ^ (96 * C)) := by
    refine transport_trans_telescope (E₃ := Real.exp (288 * C)) ?_ hmS2 hm (by linarith [hm, hmS3]) htrans01 htrans2
    rw [← Real.exp_add]
    have : 192 * C + 96 * C = 288 * C := by ring
    rw [this]
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    rcases k with ⟨_ | _ | _ | _ | v, hv⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · have hseg0_s := charPath_segment_transport hC hμ hm hV hlow 0 hs hks
    have hdiv_eq : (m + charPathLength P 0 s) / m = 1 + charPathLength P 0 s / m := add_div_self_left hm.ne'
    change PathTransport μ μ' C V (P 0) (charPathPoint P 0 s) (Real.exp (96 * C) * ((m + charPathLength P 0 s) / (m + S 0)) ^ (96 * C)) at hseg0_s
    rw [hS0, add_zero, hdiv_eq] at hseg0_s
    refine PathTransport.mono hseg0_s ?_
    have hpos : 0 ≤ 1 + charPathLength P 0 s / m := by
      have : 0 ≤ charPathLength P 0 s / m := div_nonneg (charPathLength_nonneg P 0 hs.1) hm.le
      linarith
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Real.rpow_nonneg hpos _)
  · have hseg1_s := charPath_segment_transport hC hμ hm hV hlow 1 hs hks
    have hdiv_eq : (m + charPathLength P 1 s) / m = 1 + charPathLength P 1 s / m := add_div_self_left hm.ne'
    have hpt := transport_trans_telescope (E₃ := Real.exp (400 * C)) (x := P 0) (y := P 1) (z := charPathPoint P 1 s) ?_ hmS1 hm hmC' htrans0 hseg1_s
    · rw [hdiv_eq] at hpt
      exact hpt
    · rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr (by linarith)
  · have hseg2_s := charPath_segment_transport hC hμ hm hV hlow 2 hs hks
    have hdiv_eq : (m + charPathLength P 2 s) / m = 1 + charPathLength P 2 s / m := add_div_self_left hm.ne'
    have hpt := transport_trans_telescope (E₃ := Real.exp (400 * C)) (x := P 0) (y := P 2) (z := charPathPoint P 2 s) ?_ hmS2 hm hmC' htrans01 hseg2_s
    · rw [hdiv_eq] at hpt
      exact hpt
    · rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr (by linarith)
  · have hseg3_s := charPath_segment_transport hC hμ hm hV hlow 3 hs hks
    have hdiv_eq : (m + charPathLength P 3 s) / m = 1 + charPathLength P 3 s / m := add_div_self_left hm.ne'
    have hpt := transport_trans_telescope (E₃ := Real.exp (400 * C)) (x := P 0) (y := P 3) (z := charPathPoint P 3 s) ?_ hmS3 hm hmC' htrans02 hseg3_s
    · rw [hdiv_eq] at hpt
      exact hpt
    · rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr (by linarith)

end Hilbert16.AdditiveA
