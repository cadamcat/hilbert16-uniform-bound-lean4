import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.ScaledVanishing
import Hilbert16.OneRateLayers.Pending.SchwarzOrder
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# The charge-ideal bound at scaled fast arguments
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h := Real.norm_exp_sub_one_sub_id_le (x := 1) (by simp)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  simp only [abs_one, one_pow] at h
  have : Real.exp 1 - 1 - 1 ≤ 1 := (abs_le.1 h).2
  linarith

private theorem norm_Fin_append_lt {p q : ℕ} {y : ComplexSpace p} {x : ComplexSpace q} {R : ℝ}
    (hR : 0 < R) (hy : ∀ i, ‖y i‖ < R) (hx : ∀ i, ‖x i‖ < R) :
    ‖Fin.append y x‖ < R := by
  rw [pi_norm_lt_iff hR]
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    exact hy j
  · simp only [Fin.append_right]
    exact hx j

private theorem scaled_left_diff (S : LayerSpec) {A : ℝ}
    {φ : ComplexSpace (layerFastDimension S) → ℂ}
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 (4 * A)))
    (e : ComplexSpace S.left.count) (d' : ComplexSpace S.right.count)
    {r : ℝ} (hr : ∀ l ∈ Metric.ball (0 : ℂ) r,
      Fin.append (fun k => e k * l ^ S.left.weight k) d' ∈
        Metric.ball (0 : ComplexSpace (layerFastDimension S)) (4 * A)) :
    DifferentiableOn ℂ
      (fun l : ℂ => φ (Fin.append (fun k => e k * l ^ S.left.weight k) d'))
      (Metric.ball 0 r) := by
  intro l hl
  have hmem := hr l hl
  have hφ_diff : DifferentiableAt ℂ φ
      (Fin.append (fun k => e k * l ^ S.left.weight k) d') :=
    (hφ _ hmem).differentiableAt
  have harg_diff : DifferentiableAt ℂ
      (fun l : ℂ => Fin.append (fun k => e k * l ^ S.left.weight k) d') l := by
    rw [differentiableAt_pi]
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact ((differentiableAt_id.pow (S.left.weight j)).const_mul (e j))
    · simp only [Fin.append_right]
      exact differentiableAt_const _
  exact (hφ_diff.comp l harg_diff).differentiableWithinAt

private theorem scaled_right_diff (S : LayerSpec) {A : ℝ}
    {φ : ComplexSpace (layerFastDimension S) → ℂ}
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 (4 * A)))
    (e' : ComplexSpace S.left.count) (d : ComplexSpace S.right.count)
    {r : ℝ} (hr : ∀ l ∈ Metric.ball (0 : ℂ) r,
      Fin.append e' (fun k => d k * l ^ S.right.weight k) ∈
        Metric.ball (0 : ComplexSpace (layerFastDimension S)) (4 * A)) :
    DifferentiableOn ℂ
      (fun l : ℂ => φ (Fin.append e' (fun k => d k * l ^ S.right.weight k)))
      (Metric.ball 0 r) := by
  intro l hl
  have hmem := hr l hl
  have hφ_diff : DifferentiableAt ℂ φ
      (Fin.append e' (fun k => d k * l ^ S.right.weight k)) :=
    (hφ _ hmem).differentiableAt
  have harg_diff : DifferentiableAt ℂ
      (fun l : ℂ => Fin.append e' (fun k => d k * l ^ S.right.weight k)) l := by
    rw [differentiableAt_pi]
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact differentiableAt_const _
    · simp only [Fin.append_right]
      exact ((differentiableAt_id.pow (S.right.weight j)).const_mul (d j))
  exact (hφ_diff.comp l harg_diff).differentiableWithinAt

/- Proof sketch. Let `w₀ ≥ 1` bound all weights and `r = 1 + 1 / w₀`, so `r ^ a ≤ exp 1 < 4` for every weight `a ≤ w₀` (`Real.add_one_le_exp`). Put `f λ κ = φ (Fin.append (e λ ^ a) (d κ ^ b))`; for `‖λ‖, ‖κ‖ < r` the argument has norm `< 4 A`, so `f` is holomorphic in each variable and bounded by `M`. For fixed `κ`, `λ ↦ f λ κ` vanishes to order `K + 1` (`iteratedDeriv_scaled_eq_zero`, left part, at `E = Fin.append e (d κ ^ b)`), so `‖f λ κ‖ ≤ M (‖λ‖ / r) ^ (K + 1)` (`norm_le_of_iteratedDeriv_eq_zero`). For fixed `λ`, `κ ↦ f λ κ` vanishes to order `K + 1` (right part at `E = Fin.append (e λ ^ a) d`) and is bounded by `M (‖λ‖ / r) ^ (K + 1)`, so `‖f λ κ‖ ≤ M (‖λ‖/r) ^ (K+1) (‖κ‖/r) ^ (K+1) ≤ M ‖λ κ‖ ^ (K + 1)` (`r ≥ 1`). If `M < 0` the hypotheses are contradictory (`0 ∈ ball`). -/
/-- A bounded holomorphic function on the fast disk whose retained Taylor coefficients vanish is, at fast arguments scaled by the weighted powers of two variables in the closed unit disk, bounded by the `(K + 1)`-st power of their product. -/
theorem charge_vanishing_bound (S : LayerSpec) (K : ℕ) {A M : ℝ} (hA : 0 < A)
    {φ : ComplexSpace (layerFastDimension S) → ℂ}
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 (4 * A)))
    (hM : ∀ E ∈ Metric.ball (0 : ComplexSpace (layerFastDimension S)) (4 * A), ‖φ E‖ ≤ M)
    (hvan : ∀ μ : LayerFastIndex S, chargeRetained S K μ → multiTaylorCoefficient φ μ = 0)
    {e : ComplexSpace S.left.count} {d : ComplexSpace S.right.count} (he : ‖e‖ < A) (hd : ‖d‖ < A)
    {X Y : ℂ} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    ‖φ (Fin.append (fun i => e i * X ^ S.left.weight i) (fun i => d i * Y ^ S.right.weight i))‖ ≤
      M * ‖X * Y‖ ^ (K + 1) := by
  have hM0 : 0 ≤ M := by
    have h0 : (0 : ComplexSpace (layerFastDimension S)) ∈
        Metric.ball (0 : ComplexSpace (layerFastDimension S)) (4 * A) := by
      rw [Metric.mem_ball, dist_self]
      linarith
    exact (norm_nonneg _).trans (hM 0 h0)
  set w₀ : ℕ := 1 + Finset.sum Finset.univ (fun i : Fin S.left.count => S.left.weight i) +
    Finset.sum Finset.univ (fun i : Fin S.right.count => S.right.weight i) with hw₀def
  have hw₀_pos : 0 < (w₀ : ℝ) := by
    have : 1 ≤ w₀ := by omega
    positivity
  have h_left_le : ∀ i : Fin S.left.count, S.left.weight i ≤ w₀ := by
    intro i
    have h1 : S.left.weight i ≤ Finset.sum Finset.univ (fun j => S.left.weight j) :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (S.left.weight j)) (Finset.mem_univ i)
    omega
  have h_right_le : ∀ i : Fin S.right.count, S.right.weight i ≤ w₀ := by
    intro i
    have h1 : S.right.weight i ≤ Finset.sum Finset.univ (fun j => S.right.weight j) :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (S.right.weight j)) (Finset.mem_univ i)
    omega
  set r : ℝ := 1 + 1 / (w₀ : ℝ) with hrdef
  have hr1 : 1 < r := by
    dsimp [r]
    have : 0 < 1 / (w₀ : ℝ) := one_div_pos.mpr hw₀_pos
    linarith
  have hr_ge1 : 1 ≤ r := hr1.le
  have hr0 : 0 < r := by linarith
  have hr_pow_le : ∀ a : ℕ, a ≤ w₀ → r ^ a ≤ 4 := by
    intro a ha
    have hr_le_exp : r ≤ Real.exp (1 / (w₀ : ℝ)) := by
      have h := Real.add_one_le_exp (1 / (w₀ : ℝ))
      dsimp [r]
      linarith
    have hpow : r ^ a ≤ (Real.exp (1 / (w₀ : ℝ))) ^ a :=
      pow_le_pow_left₀ hr0.le hr_le_exp a
    rw [← Real.exp_nat_mul] at hpow
    have hmul_le : (a : ℝ) * (1 / (w₀ : ℝ)) ≤ 1 := by
      rw [mul_one_div]
      exact (div_le_one hw₀_pos).mpr (Nat.cast_le.mpr ha)
    have hexp_le : Real.exp ((a : ℝ) * (1 / (w₀ : ℝ))) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr hmul_le
    have hexp_le_three : Real.exp 1 ≤ 3 := exp_one_le_three
    linarith
  have h_left_ball : ∀ (z : ℂ), ‖z‖ < r → ∀ (i : Fin S.left.count),
      ‖e i * z ^ S.left.weight i‖ < 4 * A := by
    intro z hz i
    have he_i : ‖e i‖ < A := (norm_le_pi_norm e i).trans_lt he
    have hz_pow : ‖z‖ ^ S.left.weight i ≤ 4 := by
      have h1 : ‖z‖ ^ S.left.weight i ≤ r ^ S.left.weight i :=
        pow_le_pow_left₀ (norm_nonneg z) hz.le (S.left.weight i)
      exact h1.trans (hr_pow_le (S.left.weight i) (h_left_le i))
    calc ‖e i * z ^ S.left.weight i‖ = ‖e i‖ * ‖z‖ ^ S.left.weight i := by
          rw [norm_mul, norm_pow]
      _ ≤ ‖e i‖ * 4 := mul_le_mul_of_nonneg_left hz_pow (norm_nonneg _)
      _ < 4 * A := by linarith
  have h_right_ball : ∀ (z : ℂ), ‖z‖ < r → ∀ (i : Fin S.right.count),
      ‖d i * z ^ S.right.weight i‖ < 4 * A := by
    intro z hz i
    have hd_i : ‖d i‖ < A := (norm_le_pi_norm d i).trans_lt hd
    have hz_pow : ‖z‖ ^ S.right.weight i ≤ 4 := by
      have h1 : ‖z‖ ^ S.right.weight i ≤ r ^ S.right.weight i :=
        pow_le_pow_left₀ (norm_nonneg z) hz.le (S.right.weight i)
      exact h1.trans (hr_pow_le (S.right.weight i) (h_right_le i))
    calc ‖d i * z ^ S.right.weight i‖ = ‖d i‖ * ‖z‖ ^ S.right.weight i := by
          rw [norm_mul, norm_pow]
      _ ≤ ‖d i‖ * 4 := mul_le_mul_of_nonneg_left hz_pow (norm_nonneg _)
      _ < 4 * A := by linarith
  have he_lt_4A : ∀ i : Fin S.left.count, ‖e i‖ < 4 * A := by
    intro i
    have : ‖e i‖ < A := (norm_le_pi_norm e i).trans_lt he
    linarith
  have hd_lt_4A : ∀ i : Fin S.right.count, ‖d i‖ < 4 * A := by
    intro i
    have : ‖d i‖ < A := (norm_le_pi_norm d i).trans_lt hd
    linarith
  have h_first_bound : ∀ (κ : ℂ) (hκ : κ ∈ Metric.ball (0 : ℂ) r) (l : ℂ) (hl : l ∈ Metric.ball (0 : ℂ) r),
      ‖φ (Fin.append (fun i => e i * l ^ S.left.weight i) (fun i => d i * κ ^ S.right.weight i))‖ ≤
        M * (‖l‖ / r) ^ (K + 1) := by
    intro κ hκ l hl
    set d' : ComplexSpace S.right.count := fun k => d k * κ ^ S.right.weight k with hd'def
    have hd'_lt : ∀ i, ‖d' i‖ < 4 * A := fun i => h_right_ball κ (mem_ball_zero_iff.mp hκ) i
    set E : ComplexSpace (layerFastDimension S) := Fin.append e d' with hEdef
    have hE_lt : ‖E‖ < 4 * A :=
      norm_Fin_append_lt (by linarith) he_lt_4A hd'_lt
    have h_arg_mem : ∀ t ∈ Metric.ball (0 : ℂ) r,
        Fin.append (fun k => e k * t ^ S.left.weight k) d' ∈
          Metric.ball (0 : ComplexSpace (layerFastDimension S)) (4 * A) := by
      intro t ht
      exact mem_ball_zero_iff.mpr
        (norm_Fin_append_lt (by linarith)
          (fun i => h_left_ball t (mem_ball_zero_iff.mp ht) i) hd'_lt)
    have h_diff : DifferentiableOn ℂ
        (fun t : ℂ => φ (Fin.append (fun k => e k * t ^ S.left.weight k) d'))
        (Metric.ball 0 r) :=
      scaled_left_diff S hφ e d' h_arg_mem
    have h_bound : ∀ t ∈ Metric.ball (0 : ℂ) r,
        ‖φ (Fin.append (fun k => e k * t ^ S.left.weight k) d')‖ ≤ M := by
      intro t ht
      exact hM _ (h_arg_mem t ht)
    have h_deriv_zero : ∀ i ≤ K,
        iteratedDeriv i (fun t : ℂ => φ (Fin.append (fun k => e k * t ^ S.left.weight k) d')) 0 = 0 := by
      intro i hi
      have hzero := (iteratedDeriv_scaled_eq_zero S K hφ hvan hE_lt hi).1
      have h_eq : (fun t : ℂ => φ (Fin.append
          (fun k => E (Fin.castAdd S.right.count k) * t ^ S.left.weight k)
          (fun k => E (Fin.natAdd S.left.count k)))) =
        (fun t : ℂ => φ (Fin.append (fun k => e k * t ^ S.left.weight k) d')) := by
        dsimp [E]
        simp only [Fin.append_left, Fin.append_right]
      rw [← h_eq]
      exact hzero
    exact norm_le_of_iteratedDeriv_eq_zero h_diff h_bound h_deriv_zero (mem_ball_zero_iff.mp hl)
  have hX_ball : X ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hX.trans_lt hr1
  have hY_ball : Y ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hY.trans_lt hr1
  set e' : ComplexSpace S.left.count := fun k => e k * X ^ S.left.weight k with he'def
  have he'_lt : ∀ i, ‖e' i‖ < 4 * A := fun i => h_left_ball X (mem_ball_zero_iff.mp hX_ball) i
  set E' : ComplexSpace (layerFastDimension S) := Fin.append e' d with hE'def
  have hE'_lt : ‖E'‖ < 4 * A :=
    norm_Fin_append_lt (by linarith) he'_lt hd_lt_4A
  have h_arg_mem' : ∀ t ∈ Metric.ball (0 : ℂ) r,
      Fin.append e' (fun k => d k * t ^ S.right.weight k) ∈
        Metric.ball (0 : ComplexSpace (layerFastDimension S)) (4 * A) := by
    intro t ht
    exact mem_ball_zero_iff.mpr
      (norm_Fin_append_lt (by linarith)
        he'_lt (fun i => h_right_ball t (mem_ball_zero_iff.mp ht) i))
  have h_diff' : DifferentiableOn ℂ
      (fun t : ℂ => φ (Fin.append e' (fun k => d k * t ^ S.right.weight k)))
      (Metric.ball 0 r) :=
    scaled_right_diff S hφ e' d h_arg_mem'
  have h_bound' : ∀ t ∈ Metric.ball (0 : ℂ) r,
      ‖φ (Fin.append e' (fun k => d k * t ^ S.right.weight k))‖ ≤
        M * (‖X‖ / r) ^ (K + 1) := by
    intro t ht
    exact h_first_bound t ht X hX_ball
  have h_deriv_zero' : ∀ i ≤ K,
      iteratedDeriv i (fun t : ℂ => φ (Fin.append e' (fun k => d k * t ^ S.right.weight k))) 0 = 0 := by
    intro i hi
    have hzero := (iteratedDeriv_scaled_eq_zero S K hφ hvan hE'_lt hi).2
    have h_eq : (fun t : ℂ => φ (Fin.append
        (fun k => E' (Fin.castAdd S.right.count k))
        (fun k => E' (Fin.natAdd S.left.count k) * t ^ S.right.weight k))) =
      (fun t : ℂ => φ (Fin.append e' (fun k => d k * t ^ S.right.weight k))) := by
      dsimp [E']
      simp only [Fin.append_left, Fin.append_right]
    rw [← h_eq]
    exact hzero
  have h_gY := norm_le_of_iteratedDeriv_eq_zero h_diff' h_bound' h_deriv_zero' (mem_ball_zero_iff.mp hY_ball)
  have hX_div : ‖X‖ / r ≤ ‖X‖ := div_le_self (norm_nonneg X) hr_ge1
  have hY_div : ‖Y‖ / r ≤ ‖Y‖ := div_le_self (norm_nonneg Y) hr_ge1
  have hX_pow : (‖X‖ / r) ^ (K + 1) ≤ ‖X‖ ^ (K + 1) :=
    pow_le_pow_left₀ (by positivity) hX_div (K + 1)
  have hY_pow : (‖Y‖ / r) ^ (K + 1) ≤ ‖Y‖ ^ (K + 1) :=
    pow_le_pow_left₀ (by positivity) hY_div (K + 1)
  have hmul_pow : (‖X‖ / r) ^ (K + 1) * (‖Y‖ / r) ^ (K + 1) ≤ ‖X * Y‖ ^ (K + 1) := by
    rw [norm_mul, mul_pow]
    exact mul_le_mul hX_pow hY_pow (by positivity) (by positivity)
  have hfinal : M * (‖X‖ / r) ^ (K + 1) * (‖Y‖ / r) ^ (K + 1) ≤ M * ‖X * Y‖ ^ (K + 1) := by
    calc M * (‖X‖ / r) ^ (K + 1) * (‖Y‖ / r) ^ (K + 1)
        = M * ((‖X‖ / r) ^ (K + 1) * (‖Y‖ / r) ^ (K + 1)) := mul_assoc _ _ _
      _ ≤ M * ‖X * Y‖ ^ (K + 1) := mul_le_mul_of_nonneg_left hmul_pow hM0
  exact le_trans h_gY hfinal

end Hilbert16.OneRateLayers
