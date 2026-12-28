import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.FormalGraphGevrey
import Hilbert16.AdditiveA.FormalTransform
import Hilbert16.AdditiveA.FormalTransformGevrey
import Hilbert16.AdditiveA.FormalTransformResidual
import Hilbert16.AdditiveA.Pending.FormalTransformAnalytic
import Hilbert16.AdditiveA.Pending.FormalTransformZero
import Hilbert16.AdditiveA.Pending.SchwarzOrder
import Hilbert16.AdditiveA.Pending.SumGeomDeriv
import Hilbert16.Blueprint.PrimitiveModels
/-! # The formal fiber truncation is the fiber coordinate up to `O (h u ^ 2)` -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `P^T (u) - P^T (0) - u = ∑_{1 ≤ j < J} h ^ j (T̂_j Y u - T̂_j Y 0)`
(`formalTransform_zero`: the `j = 0` term is `u - 0`). For `j ≥ 1`, `u ↦ T̂_j Y u - T̂_j Y 0`
vanishes to order two at `0` (`formal_transform_at_zero`: value `a_j - a_j`, derivative `0`),
is analytic on `ball 0 (stateRadius / 4)` (`formal_transform_analytic`) and bounded by
`2 K ^ (j+1) j!` on `‖u‖ < r₀ / 2` (`formal_transform_gevrey`), so by
`norm_le_of_iteratedDeriv_zero` (order `2`, radii `r₀/4 < r₀/2`) it is at most
`2 K ^ (j+1) j! (‖u‖ / (r₀/4)) ^ 2`. For `1 ≤ j < J` and `‖h‖ ≤ c / J`:
`‖h‖ ^ j j! ≤ ‖h‖ (c / J) ^ (j-1) j J ^ (j-1) = ‖h‖ c ^ (j-1) j` (`j! ≤ j J ^ (j-1)`). With
`c = 1 / (2 K)` (`K ≥ 1` w.l.o.g.) the sum is at most
`‖h‖ (16 ‖u‖ ^ 2 / r₀ ^ 2) ∑_j 2 K ^ 2 j (K c) ^ (j-1) ≤ ‖h‖ ‖u‖ ^ 2 · 128 K ^ 2 / r₀ ^ 2`
(`sum_succ_mul_half_pow_le`-type bound `∑ j 2^(1-j) ≤ 4`). -/
/-- On an eighth of the formal room and a quarter of the fiber disk, for
`‖h‖ ≤ c / J`, the fiber truncation is `P^T (0) + u` up to `M ‖h‖ ‖u‖ ^ 2`. -/
theorem formal_transform_trunc_quadratic (S : AdditiveASpec) {ρ₀ η₀ r₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) (hr₀ : 0 < r₀) (hr₀S : r₀ ≤ S.stateRadius / 8) :
    ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ J : ℕ, 1 ≤ J → ∀ X ∈ formalRoom S (ρ₀ / 8) η₀,
      ∀ u : ℂ, ‖u‖ ≤ r₀ / 4 → ∀ h : ℂ, ‖h‖ ≤ c / J →
        ‖formalTransformPartial S J X u h - formalTransformPartial S J X 0 h - u‖ ≤
          M * ‖h‖ * ‖u‖ ^ 2 := by
  obtain ⟨K, hK, hTgev⟩ := formal_transform_gevrey S hρ₀ hρS hρ1 hη₀ hηS hr₀ hr₀S
  have han := formal_transform_analytic S hρ₀ hρS hρ1 hη₀ hηS
  let c : ℝ := 1 / (2 * K)
  refine ⟨128 * K ^ 2 / r₀ ^ 2, c, by positivity, by positivity, ?_⟩
  intro J hJ X hX u hu h hh
  have hXwide : X ∈ formalRoom S ρ₀ η₀ :=
    formalRoom_mono S (by linarith [hρ₀] : ρ₀ / 8 ≤ ρ₀) hX
  have hXgev : X ∈ formalRoom S (ρ₀ / 4) η₀ :=
    formalRoom_mono S (by linarith [hρ₀] : ρ₀ / 8 ≤ ρ₀ / 4) hX
  have hrHalf : r₀ / 2 < S.stateRadius / 4 := by
    have hs := S.stateRadius_positive
    linarith [hr₀S]
  have hJposR : 0 < (J : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hJ)
  have hhJ : ‖h‖ * (J : ℝ) ≤ c := by
    rw [le_div_iff₀ hJposR] at hh
    exact hh
  have hc : K * c = 1 / 2 := by
    dsimp [c]
    field_simp
  have hratio : (‖u‖ / (r₀ / 4)) ^ 2 = 16 * ‖u‖ ^ 2 / r₀ ^ 2 := by
    field_simp
    ring
  have hpartial :
      formalTransformPartial S J X u h - formalTransformPartial S J X 0 h - u =
        ∑ m ∈ Finset.range (J - 1),
          (formalTransform S (m + 1) X u - formalTransform S (m + 1) X 0) * h ^ (m + 1) := by
    have hJ' : J - 1 + 1 = J := Nat.sub_add_cancel (by omega : 1 ≤ J)
    unfold formalTransformPartial
    rw [← hJ']
    simp only [Finset.sum_range_succ']
    simp only [formalTransform_zero, pow_zero, mul_one]
    have hn : J - 1 + 1 - 1 = J - 1 := by omega
    rw [hn]
    calc
      (∑ k ∈ Finset.range (J - 1), formalTransform S (k + 1) X u * h ^ (k + 1) + u) -
          (∑ k ∈ Finset.range (J - 1), formalTransform S (k + 1) X 0 * h ^ (k + 1) + 0) - u =
        (∑ k ∈ Finset.range (J - 1), formalTransform S (k + 1) X u * h ^ (k + 1)) -
          (∑ k ∈ Finset.range (J - 1), formalTransform S (k + 1) X 0 * h ^ (k + 1)) := by ring
      _ = ∑ k ∈ Finset.range (J - 1),
          (formalTransform S (k + 1) X u - formalTransform S (k + 1) X 0) * h ^ (k + 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro k hk
        ring
  have hschwarz : ∀ m < J - 1,
      ‖formalTransform S (m + 1) X u - formalTransform S (m + 1) X 0‖ ≤
        2 * K ^ (m + 2) * ((m + 1).factorial : ℝ) * (‖u‖ / (r₀ / 4)) ^ 2 := by
    intro m hm
    let j := m + 1
    have hj : 0 < j := by dsimp [j]; omega
    let g : ℂ → ℂ := fun v => formalTransform S j X v - formalTransform S j X 0
    have hd : DifferentiableOn ℂ g (Metric.ball 0 (r₀ / 2)) := by
      intro v hv
      rw [mem_ball_zero_iff] at hv
      have hp : (X, v) ∈ formalRoom S ρ₀ η₀ ×ˢ Metric.ball 0 (S.stateRadius / 4) := by
        exact ⟨hXwide, by rw [mem_ball_zero_iff]; exact lt_trans hv hrHalf⟩
      have ha := (han j).1 (X, v) hp
      have hmap : AnalyticAt ℂ (fun z : ℂ => (X, z)) v :=
        analyticAt_const.prod analyticAt_id
      exact ((ha.comp_of_eq hmap rfl).differentiableAt.sub_const _).differentiableWithinAt
    obtain ⟨_, hder⟩ :=
      formal_transform_at_zero S hρ₀ hρS hρ1 hη₀ hηS j X hXwide
    have hjne : j ≠ 0 := by dsimp [j]; omega
    have hder0 : deriv (formalTransform S j X) 0 = 0 := by
      simpa [hjne] using hder
    have hvan : ∀ k < 2, iteratedDeriv k g 0 = 0 := by
      intro k hk
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · simp [g]
      · simpa [g] using hder0
    have hM : ∀ v ∈ Metric.closedBall (0 : ℂ) (r₀ / 4),
        ‖g v‖ ≤ 2 * K ^ (j + 1) * (j.factorial : ℝ) := by
      intro v hv
      rw [mem_closedBall_zero_iff] at hv
      have hv' : ‖v‖ < r₀ / 2 := by linarith
      have hvgev := hTgev j X hXgev v hv'
      have h0gev := hTgev j X hXgev 0 (by simp; positivity)
      dsimp [g]
      calc
        ‖formalTransform S j X v - formalTransform S j X 0‖ ≤
            ‖formalTransform S j X v‖ + ‖formalTransform S j X 0‖ := norm_sub_le _ _
        _ ≤ K ^ (j + 1) * (j.factorial : ℝ) + K ^ (j + 1) * (j.factorial : ℝ) :=
            add_le_add hvgev h0gev
        _ = 2 * K ^ (j + 1) * (j.factorial : ℝ) := by ring
    have h := norm_le_of_iteratedDeriv_zero (f := g) (ρ := r₀ / 4) (ρ' := r₀ / 2)
        (M := 2 * K ^ (j + 1) * (j.factorial : ℝ)) (J := 2)
        (by positivity) (by linarith) hd hvan hM (h₀ := u) (by linarith [hu])
    simpa [g, j] using h
  have hterm : ∀ m < J - 1,
      ‖(formalTransform S (m + 1) X u - formalTransform S (m + 1) X 0) * h ^ (m + 1)‖ ≤
        (32 * K ^ 2 / r₀ ^ 2) * ‖h‖ * ‖u‖ ^ 2 * (((m : ℝ) + 1) * (1 / 2) ^ m) := by
    intro m hm
    have hmJ : m ≤ J := by omega
    have hmJR : (m : ℝ) ≤ (J : ℝ) := by exact_mod_cast hmJ
    have hfac : ((m + 1).factorial : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (J : ℝ) ^ m := by
      rw [Nat.factorial_succ]
      push_cast
      have hfm : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by
        exact_mod_cast Nat.factorial_le_pow m
      exact mul_le_mul_of_nonneg_left (hfm.trans (by gcongr)) (by positivity)
    have hpowfac : ‖h‖ ^ (m + 1) * ((m + 1).factorial : ℝ) ≤
        ‖h‖ * ((m + 1 : ℕ) : ℝ) * c ^ m := by
      calc
        ‖h‖ ^ (m + 1) * ((m + 1).factorial : ℝ) ≤
            ‖h‖ ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * (J : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left hfac (pow_nonneg (norm_nonneg _) _)
        _ = ‖h‖ * ((m + 1 : ℕ) : ℝ) * (‖h‖ * (J : ℝ)) ^ m := by
          rw [pow_succ, mul_pow]
          push_cast
          ring
        _ ≤ ‖h‖ * ((m + 1 : ℕ) : ℝ) * c ^ m := by
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hhJ _) (by positivity)
    have hKpow : K ^ ((m + 1) + 1) = K ^ (m + 2) := by congr 1
    have hKc : K ^ (m + 2) * c ^ m = K ^ 2 * (K * c) ^ m := by
      calc
        K ^ (m + 2) * c ^ m = K ^ 2 * (K ^ m * c ^ m) := by
          rw [show m + 2 = 2 + m by omega, pow_add]
          ring
        _ = K ^ 2 * (K * c) ^ m := by rw [← mul_pow]
    rw [norm_mul, norm_pow]
    calc
      ‖formalTransform S (m + 1) X u - formalTransform S (m + 1) X 0‖ *
          ‖h‖ ^ (m + 1) ≤
        (2 * K ^ ((m + 1) + 1) * ((m + 1).factorial : ℝ) *
          (‖u‖ / (r₀ / 4)) ^ 2) * ‖h‖ ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (hschwarz m hm) (pow_nonneg (norm_nonneg _) _)
      _ = (2 * K ^ (m + 2) * (‖u‖ / (r₀ / 4)) ^ 2) *
          (‖h‖ ^ (m + 1) * ((m + 1).factorial : ℝ)) := by rw [hKpow]; ring
      _ ≤ (2 * K ^ (m + 2) * (‖u‖ / (r₀ / 4)) ^ 2) *
          (‖h‖ * ((m + 1 : ℕ) : ℝ) * c ^ m) :=
            mul_le_mul_of_nonneg_left hpowfac (by positivity)
      _ = 2 * (K ^ (m + 2) * c ^ m) * (‖u‖ / (r₀ / 4)) ^ 2 *
          ‖h‖ * ((m + 1 : ℕ) : ℝ) := by ring
      _ = (32 * K ^ 2 / r₀ ^ 2) * ‖h‖ * ‖u‖ ^ 2 *
          (((m : ℝ) + 1) * (1 / 2) ^ m) := by
            rw [hKc, hc, hratio]
            push_cast
            ring
  have hsum :
      ∑ m ∈ Finset.range (J - 1),
          ‖(formalTransform S (m + 1) X u - formalTransform S (m + 1) X 0) * h ^ (m + 1)‖ ≤
        (32 * K ^ 2 / r₀ ^ 2) * ‖h‖ * ‖u‖ ^ 2 * 4 := by
    calc
      _ ≤ ∑ m ∈ Finset.range (J - 1),
          (32 * K ^ 2 / r₀ ^ 2) * ‖h‖ * ‖u‖ ^ 2 * (((m : ℝ) + 1) * (1 / 2) ^ m) :=
            Finset.sum_le_sum (fun m hm => hterm m (Finset.mem_range.mp hm))
      _ = (32 * K ^ 2 / r₀ ^ 2) * ‖h‖ * ‖u‖ ^ 2 *
          ∑ m ∈ Finset.range (J - 1), ((m : ℝ) + 1) * (1 / 2) ^ m := by
            rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_succ_mul_half_pow_le (J - 1)) (by positivity)
  calc
    ‖formalTransformPartial S J X u h - formalTransformPartial S J X 0 h - u‖ =
        ‖∑ m ∈ Finset.range (J - 1),
          (formalTransform S (m + 1) X u - formalTransform S (m + 1) X 0) * h ^ (m + 1)‖ :=
      by rw [hpartial]
    _ ≤ ∑ m ∈ Finset.range (J - 1),
          ‖(formalTransform S (m + 1) X u - formalTransform S (m + 1) X 0) * h ^ (m + 1)‖ :=
        norm_sum_le _ _
    _ ≤ (32 * K ^ 2 / r₀ ^ 2) * ‖h‖ * ‖u‖ ^ 2 * 4 := hsum
    _ = (128 * K ^ 2 / r₀ ^ 2) * ‖h‖ * ‖u‖ ^ 2 := by ring

end Hilbert16.AdditiveA
