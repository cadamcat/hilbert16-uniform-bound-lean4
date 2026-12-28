import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.FormalGraphGevrey
import Hilbert16.AdditiveA.FormalTransform
import Hilbert16.AdditiveA.Pending.FormalGraphAnalytic
import Hilbert16.AdditiveA.Pending.FormalTransformAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-! # The formal fiber change at zero fiber coordinate -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Induction on `j` (`formalTransform_zero`, `formalTransform_succ`).
`T̂_0 Y u = u`: value `0 = formalGraph S 0 Y` (`formalGraph_zero`), derivative `1`.
Step: `fiberInv F 0 = -F 0` (the series vanishes at `0`) and `deriv (fiberInv F) 0 = 0`
(`fiberInv F u + F 0` is a convergent power series starting at `u ^ 2`, as `F` is analytic
near `0`; `formal_transform_analytic` gives the analyticity of `formalTransformRHS` in `u`).
At `u = 0` the slope sum vanishes (factor `u`), the Euler term is that of
`Y' ↦ T̂_j Y' 0 = formalGraph S j Y'` on the open room (`fderiv` agrees for functions equal
near `Y`; `formal_graph_analytic` gives openness), and the truncation
`∑_{i ≤ j} T̂_i Y 0 h ^ i = (formalGraphState S j).1 Y h` (`formalGraphState_fst`), so
`formalTransformRHS S (formalTransform S) j Y 0 = formalForcing S (formalGraphState S j).1 j Y
- (formalEuler S (formalGraph S j) Y - j * formalGraph S j Y)`; compare with
`formalGraph_succ`. -/
theorem fiberInv_zero (F : ℂ → ℂ) : fiberInv F 0 = -F 0 := by
  unfold fiberInv
  have hzero : (fun m : ℕ => iteratedDeriv (m + 2) F 0 / ((m + 2).factorial : ℂ) /
      ((m + 1 : ℕ) : ℂ) * (0 : ℂ) ^ (m + 2)) = fun _ => 0 := by
    funext m
    rw [zero_pow (by omega), mul_zero]
  rw [hzero, tsum_zero, add_zero]

lemma hasDerivAt_zero_of_quadratic {f : ℂ → ℂ} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hf : ∀ u ∈ ball (0 : ℂ) r, ‖f u‖ ≤ C * ‖u‖ ^ 2) :
    HasDerivAt f 0 0 := by
  have hf0 : f 0 = 0 := by
    have h := hf 0 (mem_ball_self hr)
    simp only [norm_zero, sq, mul_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  rw [hasDerivAt_iff_isLittleO]
  simp only [hf0, sub_zero, smul_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hCε : 0 < (C + 1) := by linarith
  have hδ_pos : 0 < min r (ε / (C + 1)) := lt_min hr (div_pos hε hCε)
  filter_upwards [ball_mem_nhds (0 : ℂ) hδ_pos] with u hu
  rw [mem_ball_zero_iff] at hu
  have hur : u ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr (hu.trans_le (min_le_left _ _))
  have hbound := hf u hur
  have hu_le : ‖u‖ ≤ ε / (C + 1) := hu.le.trans (min_le_right _ _)
  calc
    ‖f u‖ ≤ C * ‖u‖ ^ 2 := hbound
    _ = (C * ‖u‖) * ‖u‖ := by ring
    _ ≤ (C * (ε / (C + 1))) * ‖u‖ := by
      gcongr
    _ ≤ ε * ‖u‖ := by
      have h1 : C * (ε / (C + 1)) ≤ ε := by
        have hdiv : (C * ε) / (C + 1) ≤ ε := by
          rw [div_le_iff₀ hCε]
          nlinarith
        have heq : C * (ε / (C + 1)) = (C * ε) / (C + 1) := by ring
        linarith
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

lemma hasDerivAt_tsum_pow_two (c : ℕ → ℂ) :
    HasDerivAt (fun u : ℂ => ∑' m : ℕ, c m * u ^ (m + 2)) 0 0 := by
  by_cases hsum : ∃ u₀ : ℂ, u₀ ≠ 0 ∧ Summable (fun m => c m * u₀ ^ (m + 2))
  · obtain ⟨u₀, hu₀, hsm⟩ := hsum
    have hsm_norm : Summable (fun m => ‖c m * u₀ ^ (m + 2)‖) := summable_norm_iff.mpr hsm
    set r₀ := ‖u₀‖
    have hr₀ : 0 < r₀ := norm_pos_iff.mpr hu₀
    set M := ∑' m, ‖c m * u₀ ^ (m + 2)‖
    have hM_nonneg : 0 ≤ M := tsum_nonneg fun m => norm_nonneg _
    have hterm_le : ∀ m, ‖c m‖ * r₀ ^ (m + 2) ≤ M := by
      intro m
      have hle := hsm_norm.le_tsum m (fun j _ => norm_nonneg _)
      have heq : ‖c m * u₀ ^ (m + 2)‖ = ‖c m‖ * r₀ ^ (m + 2) := by
        simp only [norm_mul, norm_pow]
        rfl
      rwa [← heq]
    set r := r₀ / 2
    have hr : 0 < r := half_pos hr₀
    set C := 2 * M / r₀ ^ 2
    have hC : 0 ≤ C := by positivity
    apply hasDerivAt_zero_of_quadratic (r := r) (C := C) hr hC
    intro u hu
    rw [mem_ball_zero_iff] at hu
    have hgeom : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hgeom_val : (∑' m : ℕ, (1 / 2 : ℝ) ^ m) = 2 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hmaj_sum : Summable (fun m => (M / r₀ ^ 2 * ‖u‖ ^ 2) * (1 / 2 : ℝ) ^ m) :=
      hgeom.mul_left _
    have hmaj_tsum : (∑' m, (M / r₀ ^ 2 * ‖u‖ ^ 2) * (1 / 2 : ℝ) ^ m) = C * ‖u‖ ^ 2 := by
      rw [tsum_mul_left, hgeom_val]
      ring
    have hle_term : ∀ m, ‖c m * u ^ (m + 2)‖ ≤ (M / r₀ ^ 2 * ‖u‖ ^ 2) * (1 / 2) ^ m := by
      intro m
      have h1 : ‖c m * u ^ (m + 2)‖ = ‖c m‖ * ‖u‖ ^ 2 * ‖u‖ ^ m := by
        simp only [norm_mul, norm_pow]
        rw [pow_add]
        ring
      have h3 : ‖u‖ ^ m ≤ (r₀ / 2) ^ m := pow_le_pow_left₀ (norm_nonneg _) hu.le m
      have h4 := hterm_le m
      have hr₀_pow : r₀ ^ (m + 2) = r₀ ^ 2 * r₀ ^ m := by
        rw [pow_add]
        ring
      rw [hr₀_pow] at h4
      have hr0_pos : 0 < r₀ ^ 2 * r₀ ^ m := mul_pos (sq_pos_of_pos hr₀) (pow_pos hr₀ m)
      have hcm : ‖c m‖ ≤ M / (r₀ ^ 2 * r₀ ^ m) := (le_div_iff₀ hr0_pos).mpr (by linarith [h4])
      calc
        ‖c m * u ^ (m + 2)‖ = ‖c m‖ * ‖u‖ ^ 2 * ‖u‖ ^ m := h1
        _ ≤ (M / (r₀ ^ 2 * r₀ ^ m)) * ‖u‖ ^ 2 * (r₀ / 2) ^ m := by
          gcongr
        _ = (M / r₀ ^ 2 * ‖u‖ ^ 2) * (1 / 2) ^ m := by
          rw [div_pow]
          have hr₀m_ne : r₀ ^ m ≠ 0 := ne_of_gt (pow_pos hr₀ m)
          have hpow : (1 / 2 : ℝ) ^ m * 2 ^ m = 1 := by
            rw [← mul_pow]
            norm_num
          field_simp
          calc
            M * ‖u‖ ^ 2 = M * ‖u‖ ^ 2 * 1 := by ring
            _ = M * ‖u‖ ^ 2 * ((1 / 2 : ℝ) ^ m * 2 ^ m) := by rw [hpow]
            _ = M * ‖u‖ ^ 2 * 2 ^ m * (1 / 2 : ℝ) ^ m := by ring
    have hsum_u : Summable (fun m => ‖c m * u ^ (m + 2)‖) :=
      hmaj_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hle_term
    have htsum_le : (∑' m, ‖c m * u ^ (m + 2)‖) ≤ C * ‖u‖ ^ 2 := by
      rw [← hmaj_tsum]
      exact hsum_u.tsum_le_tsum hle_term hmaj_sum
    have hnorm_tsum : ‖∑' m, c m * u ^ (m + 2)‖ ≤ ∑' m, ‖c m * u ^ (m + 2)‖ :=
      norm_tsum_le_tsum_norm hsum_u
    exact hnorm_tsum.trans htsum_le
  · push Not at hsum
    apply hasDerivAt_zero_of_quadratic (r := 1) (C := 0) zero_lt_one le_rfl
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      have hz : (fun m : ℕ => c m * (0 : ℂ) ^ (m + 2)) = fun _ => 0 := by
        funext m; rw [zero_pow (by omega), mul_zero]
      rw [hz, tsum_zero]
      simp
    · have hns : ¬ Summable (fun m => c m * u ^ (m + 2)) := hsum u hu0
      rw [tsum_eq_zero_of_not_summable hns]
      simp

lemma hasDerivAt_fiberInv_zero (F : ℂ → ℂ) : HasDerivAt (fiberInv F) 0 0 := by
  have hconst : HasDerivAt (fun _ : ℂ => -F 0) 0 0 := hasDerivAt_const 0 (-F 0)
  set c : ℕ → ℂ := fun m => iteratedDeriv (m + 2) F 0 / ((m + 2).factorial : ℂ) /
    ((m + 1 : ℕ) : ℂ)
  have hseries : HasDerivAt (fun u : ℂ => ∑' m : ℕ, c m * u ^ (m + 2)) 0 0 :=
    hasDerivAt_tsum_pow_two c
  have h_eq : fiberInv F = (fun _ => -F 0) + (fun u => ∑' m, c m * u ^ (m + 2)) := rfl
  rw [h_eq]
  have hsum := hconst.add hseries
  rw [add_zero] at hsum
  exact hsum

theorem deriv_fiberInv_zero (F : ℂ → ℂ) : deriv (fiberInv F) 0 = 0 :=
  (hasDerivAt_fiberInv_zero F).deriv

lemma formalTransformRHS_zero (S : AdditiveASpec) (T : ℕ → FormalPoint S → ℂ → ℂ) (j : ℕ)
    (Y : FormalPoint S) :
    formalTransformRHS S T j Y 0 =
      formalForcing S (fun Y' h => formalTransformTrunc T j Y' 0 h) j Y -
        (formalEuler S (fun Y' => T j Y' 0) Y - (j : ℂ) * T j Y 0) := by
  unfold formalTransformRHS
  have hsum : (∑ k ∈ Finset.range (j + 1), formalSlope S (j - k) Y * ((0 : ℂ) * deriv (T k Y) 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp only [zero_mul, mul_zero]
  rw [hsum, sub_zero]

lemma formalEuler_congr (S : AdditiveASpec) {f g : FormalPoint S → ℂ} {Y : FormalPoint S}
    (hfg : Filter.EventuallyEq (nhds Y) f g) : formalEuler S f Y = formalEuler S g Y := by
  unfold formalEuler
  rw [hfg.fderiv_eq]

lemma formalForcing_congr (S : AdditiveASpec) {P Q : FormalPoint S → ℂ → ℂ} (j : ℕ)
    (Y : FormalPoint S) (hPQ : ∀ h, P Y h = Q Y h) :
    formalForcing S P j Y = formalForcing S Q j Y := by
  unfold formalForcing
  have heq : (fun h => formalField S Y (P Y h)) = (fun h => formalField S Y (Q Y h)) := by
    funext h
    rw [hPQ h]
  rw [heq]

/-- At zero fiber coordinate the formal fiber change is the formal graph and
its fiber derivative is `1` at slow order zero and `0` afterwards. -/
theorem formal_transform_at_zero (S : AdditiveASpec) {ρ₀ η₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) :
    ∀ j, ∀ Y ∈ formalRoom S ρ₀ η₀, formalTransform S j Y 0 = formalGraph S j Y ∧
      deriv (formalTransform S j Y) 0 = if j = 0 then 1 else 0 := by
  intro j
  refine Nat.strong_induction_on j fun j ih => fun Y hY => ?_
  by_cases hj0 : j = 0
  · subst hj0
    refine ⟨?_, ?_⟩
    · rw [formalTransform_zero]
      have : formalGraph S 0 Y = 0 := rfl
      rw [this]
    · rw [if_pos rfl]
      have heq : formalTransform S 0 Y = fun u => u := by
        funext u
        exact formalTransform_zero S Y u
      rw [heq]
      exact congr_fun deriv_id'' 0
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    refine ⟨?_, ?_⟩
    · rw [formalTransform_succ, fiberInv_zero]
      rw [formalTransformRHS_zero]
      have heuler_evt : Filter.EventuallyEq (nhds Y) (fun Y' => formalTransform S k Y' 0) (formalGraph S k) := by
        have hroom_open : IsOpen (formalRoom S ρ₀ η₀) :=
          (formal_graph_analytic S hρ₀ hρS hρ1 hη₀ hηS).1
        have hnhds : formalRoom S ρ₀ η₀ ∈ nhds Y := hroom_open.mem_nhds hY
        exact Filter.Eventually.mono hnhds (fun Y' hY' => (ih k (by omega) Y' hY').1)
      have heuler : formalEuler S (fun Y' => formalTransform S k Y' 0) Y =
          formalEuler S (formalGraph S k) Y := formalEuler_congr S heuler_evt
      have hval : formalTransform S k Y 0 = formalGraph S k Y :=
        (ih k (by omega) Y hY).1
      have hforcing : formalForcing S (fun Y' h => formalTransformTrunc (formalTransform S) k Y' 0 h) k Y =
          formalForcing S (formalGraphState S k).1 k Y := by
        apply formalForcing_congr
        intro h
        unfold formalTransformTrunc
        rw [formalGraphState_fst]
        apply Finset.sum_congr rfl
        intro i hi
        have hi_lt : i < k + 1 := Finset.mem_range.mp hi
        have hi_val : formalTransform S i Y 0 = formalGraph S i Y :=
          (ih i (by omega) Y hY).1
        rw [hi_val]
      rw [heuler, hval, hforcing]
      have hsucc := formalGraph_succ S k Y
      rw [hsucc]
      ring
    · rw [if_neg (by omega)]
      have heq : formalTransform S (k + 1) Y = fun u =>
          (formalDiagonal S Y)⁻¹ * fiberInv (formalTransformRHS S (formalTransform S) k Y) u := by
        funext u
        exact formalTransform_succ S k Y u
      rw [heq]
      have hderiv := HasDerivAt.const_mul (formalDiagonal S Y)⁻¹
        (hasDerivAt_fiberInv_zero (formalTransformRHS S (formalTransform S) k Y))
      rw [mul_zero] at hderiv
      exact hderiv.deriv

end Hilbert16.AdditiveA
