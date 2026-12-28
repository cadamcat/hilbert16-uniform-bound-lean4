import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.DoubleBinWindowDefect
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
/-! # Independent defects of doubly bin-weighted finite sums of products -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint

/-- Every independent jet of the zero function vanishes. -/
private theorem complexIndependentJet_zero_const {n : ℕ} (word : List (ComplexDerivativeSlot n)) :
    complexIndependentJet word (fun _ : ComplexSpace n => (0 : ℂ)) = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨j, b⟩ := s
    funext x
    simp [complexIndependentJet, ih]

/-- A common radius, at most one, below finitely many positive radii. -/
private theorem exists_common_radius_le_one {ι : Type} [Fintype ι] (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ i, ρ ≤ r i := by
  have hpos : ∀ i, 0 < 1 / r i := fun i => one_div_pos.mpr (hr i)
  have hS : 0 ≤ ∑ i, 1 / r i := Finset.sum_nonneg fun i _ => (hpos i).le
  refine ⟨1 / (1 + ∑ i, 1 / r i), div_pos one_pos (by linarith), ?_, fun i => ?_⟩
  · rw [div_le_one (by linarith)]
    linarith
  · have h1 : 1 / r i ≤ ∑ j, 1 / r j :=
      Finset.single_le_sum (f := fun j => 1 / r j) (fun j _ => (hpos j).le) (Finset.mem_univ i)
    calc 1 / (1 + ∑ j, 1 / r j) ≤ 1 / (1 / r i) :=
          one_div_le_one_div_of_le (hpos i) (by linarith)
      _ = r i := one_div_one_div _

/-- Finite sums of products: the difference of two sums with a common factor in front is bounded by the
sum of the products of the factor bound and the difference bound. -/
private theorem norm_sum_mul_sub_le_of_bounds {ι : Type} [Fintype ι] (F G G' : ι → ℂ)
    (a b : ι → ℝ) (ha : ∀ i, ‖F i‖ ≤ a i) (hb : ∀ i, ‖G i - G' i‖ ≤ b i)
    (ha0 : ∀ i, 0 ≤ a i) :
    ‖(∑ i, F i * G i) - ∑ i, F i * G' i‖ ≤ ∑ i, a i * b i := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul (ha i) (hb i) (norm_nonneg _) (ha0 i)

/-- The sum of the products of the bounds, with exponents at most those of the common exponent. -/
private theorem sum_exp_bound_le {ι : Type} [Fintype ι] (M₁ M₀ C₀ C₁ : ι → ℝ)
    (hM₁ : ∀ i, 0 ≤ M₁ i) (hM₀ : ∀ i, 0 ≤ M₀ i)
    (CT t δ : ℝ) (hCT : ∀ i, C₀ i + C₁ i ≤ CT) (ht : 0 ≤ t) (hδ : 0 ≤ δ) :
    ∑ i, (M₁ i * Real.exp (C₁ i * t)) * (M₀ i * Real.exp (C₀ i * t) * δ) ≤
      (∑ i, M₁ i * M₀ i) * Real.exp (CT * t) * δ := by
  calc ∑ i, (M₁ i * Real.exp (C₁ i * t)) * (M₀ i * Real.exp (C₀ i * t) * δ)
      ≤ ∑ i, M₁ i * M₀ i * Real.exp (CT * t) * δ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have he : Real.exp (C₁ i * t) * Real.exp (C₀ i * t) ≤ Real.exp (CT * t) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1 : C₁ i * t + C₀ i * t = (C₀ i + C₁ i) * t := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_right (hCT i) ht
        have hnn : 0 ≤ M₁ i * M₀ i * δ := mul_nonneg (mul_nonneg (hM₁ i) (hM₀ i)) hδ
        calc (M₁ i * Real.exp (C₁ i * t)) * (M₀ i * Real.exp (C₀ i * t) * δ)
            = (M₁ i * M₀ i * δ) * (Real.exp (C₁ i * t) * Real.exp (C₀ i * t)) := by ring
          _ ≤ (M₁ i * M₀ i * δ) * Real.exp (CT * t) := mul_le_mul_of_nonneg_left he hnn
          _ = M₁ i * M₀ i * Real.exp (CT * t) * δ := by ring
    _ = (∑ i, M₁ i * M₀ i) * Real.exp (CT * t) * δ := by
        rw [Finset.sum_mul, Finset.sum_mul]

/-- The double-bin analogue of `binWindow_finite_product_defect_bound`: differences of the active terms in
the outer bin index bounded by `M₀ e^{C₀ t} δQ`, in the inner bin index by `M₀ e^{C₀ t} δq`.

Proof sketch. As `binWindow_finite_product_defect_bound` (common ball `B`, `T p p' := ∑_i f_i term_{i,p,p'}`),
applying `doubleBinWindow_defect_bound N` (`DoubleBinWindowDefect.lean`) with
`εQ := (∑ M₁ M₀) e^{C t} δQ`, `εq := (∑ M₁ M₀) e^{C t} δq`.
Source: `06-additive.tex:1436–1460,1534–1550`. -/
theorem binWindow_finite_product_double_defect_bound {ι : Type} [Fintype ι] (N : ℕ)
    (ρ₀ ρ₁ M₀ M₁ c₀ c₁ C₀ C₁ : ι → ℝ)
    (hρ₀ : ∀ i, 0 < ρ₀ i) (hρ₁ : ∀ i, 0 < ρ₁ i)
    (hM₀ : ∀ i, 0 ≤ M₀ i) (hM₁ : ∀ i, 0 ≤ M₁ i)
    (hc₀ : ∀ i, 0 ≤ c₀ i) (hc₁ : ∀ i, 0 ≤ c₁ i)
    (hC₀ : ∀ i, 0 ≤ C₀ i) (hC₁ : ∀ i, 0 ≤ C₁ i) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (d : ℕ) (LQ Lq : ComplexSpace d → ℂ)
        (f : ι → ComplexSpace d → ℂ)
        (term : ι → ℤ → ℤ → ComplexSpace d → ℂ)
        (x : ComplexSpace d) (t δQ δq : ℝ), 0 ≤ t → 0 ≤ δQ → 0 ≤ δq →
        (∀ i, AnalyticOnNhd ℂ LQ (Metric.ball x (ρ₀ i * Real.exp (-(c₀ i * t)))) ∧
          AnalyticOnNhd ℂ Lq (Metric.ball x (ρ₀ i * Real.exp (-(c₀ i * t)))) ∧
          (∀ y ∈ Metric.ball x (ρ₀ i * Real.exp (-(c₀ i * t))), ‖LQ y - LQ x‖ ≤ 1 / 64) ∧
          (∀ y ∈ Metric.ball x (ρ₀ i * Real.exp (-(c₀ i * t))), ‖Lq y - Lq x‖ ≤ 1 / 64) ∧
          AnalyticOnNhd ℂ (f i) (Metric.ball x (ρ₁ i * Real.exp (-(c₁ i * t)))) ∧
          (∀ y ∈ Metric.ball x (ρ₁ i * Real.exp (-(c₁ i * t))),
            ‖f i y‖ ≤ M₁ i * Real.exp (C₁ i * t)) ∧
          ∀ p ∈ Finset.Icc (⌊16 * (LQ x).re⌋ - 1) (⌊16 * (LQ x).re⌋ + 2),
            ∀ p' ∈ Finset.Icc (⌊16 * (Lq x).re⌋ - 1) (⌊16 * (Lq x).re⌋ + 2),
              AnalyticOnNhd ℂ (term i p p') (Metric.ball x (ρ₀ i * Real.exp (-(c₀ i * t)))) ∧
              (∀ y ∈ Metric.ball x (ρ₀ i * Real.exp (-(c₀ i * t))),
                ‖term i p p' y - term i ⌊16 * (LQ x).re⌋ p' y‖ ≤ M₀ i * Real.exp (C₀ i * t) * δQ) ∧
              ∀ y ∈ Metric.ball x (ρ₀ i * Real.exp (-(c₀ i * t))),
                ‖term i p p' y - term i p ⌊16 * (Lq x).re⌋ y‖ ≤ M₀ i * Real.exp (C₀ i * t) * δq) →
        ∀ word : List (ComplexDerivativeSlot d), word.length ≤ N → ∀ c : Fin d,
          ‖complexIndependentJet ((c, true) :: word)
              (fun y => ∑ᶠ p : ℤ, (binBump (16 * (LQ y).re - p) : ℂ) *
                ∑ᶠ p' : ℤ, (binBump (16 * (Lq y).re - p') : ℂ) *
                  ∑ i : ι, f i y * term i p p' y) x -
            Complex.I * complexIndependentJet ((c, false) :: word)
              (fun y => ∑ᶠ p : ℤ, (binBump (16 * (LQ y).re - p) : ℂ) *
                ∑ᶠ p' : ℤ, (binBump (16 * (Lq y).re - p') : ℂ) *
                  ∑ i : ι, f i y * term i p p' y) x‖ ≤ A * Real.exp (B * t) * (δQ + δq) := by
  obtain ⟨CD, hCD0, hCD⟩ := doubleBinWindow_defect_bound N
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
    intro d LQ Lq f term x t δQ δq _ _ _ _ word _ c
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, finsum_zero,
      complexIndependentJet_zero_const]
    simp
  · obtain ⟨i₀⟩ := hι
    obtain ⟨ρ, hρ0, hρ1, hρle⟩ := exists_common_radius_le_one
      (fun i => min (ρ₀ i) (ρ₁ i)) (fun i => lt_min (hρ₀ i) (hρ₁ i))
    obtain ⟨cT, hcT0, hcT⟩ : ∃ cT : ℝ, 0 ≤ cT ∧ ∀ i, c₀ i ≤ cT ∧ c₁ i ≤ cT := by
      refine ⟨∑ i, (c₀ i + c₁ i), Finset.sum_nonneg fun i _ => add_nonneg (hc₀ i) (hc₁ i),
        fun i => ?_⟩
      have h : c₀ i + c₁ i ≤ ∑ j, (c₀ j + c₁ j) :=
        Finset.single_le_sum (f := fun j => c₀ j + c₁ j)
          (fun j _ => add_nonneg (hc₀ j) (hc₁ j)) (Finset.mem_univ i)
      exact ⟨by linarith [hc₁ i], by linarith [hc₀ i]⟩
    obtain ⟨CT, hCT0, hCT⟩ : ∃ CT : ℝ, 0 ≤ CT ∧ ∀ i, C₀ i + C₁ i ≤ CT := by
      refine ⟨∑ i, (C₀ i + C₁ i), Finset.sum_nonneg fun i _ => add_nonneg (hC₀ i) (hC₁ i),
        fun i => ?_⟩
      exact Finset.single_le_sum (f := fun j => C₀ j + C₁ j)
        (fun j _ => add_nonneg (hC₀ j) (hC₁ j)) (Finset.mem_univ i)
    have hS0 : 0 ≤ ∑ i, M₁ i * M₀ i := Finset.sum_nonneg fun i _ => mul_nonneg (hM₁ i) (hM₀ i)
    refine ⟨CD * (∑ i, M₁ i * M₀ i) / ρ ^ (N + 1), CT + ((N : ℝ) + 1) * cT,
      div_nonneg (mul_nonneg hCD0 hS0) (pow_nonneg hρ0.le _),
      add_nonneg hCT0 (mul_nonneg (by positivity) hcT0), ?_⟩
    intro d LQ Lq f term x t δQ δq ht hδQ hδq hyp word hword c
    obtain ⟨ρD, hρD⟩ : ∃ r : ℝ, r = ρ * Real.exp (-(cT * t)) := ⟨_, rfl⟩
    have hexp1 : Real.exp (-(cT * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hcT0 ht))
    have hexp0 : 0 < Real.exp (-(cT * t)) := Real.exp_pos _
    have hρD0 : 0 < ρD := by rw [hρD]; exact mul_pos hρ0 hexp0
    have hρD1 : ρD ≤ 1 := by
      rw [hρD]
      exact (mul_le_mul hρ1 hexp1 hexp0.le zero_le_one).trans (by norm_num)
    have hball₀ : ∀ i, Metric.ball x ρD ⊆ Metric.ball x (ρ₀ i * Real.exp (-(c₀ i * t))) := by
      intro i
      refine Metric.ball_subset_ball ?_
      rw [hρD]
      have hr : ρ ≤ ρ₀ i := (hρle i).trans (min_le_left _ _)
      have he : Real.exp (-(cT * t)) ≤ Real.exp (-(c₀ i * t)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (hcT i).1 ht))
      exact mul_le_mul hr he hexp0.le (lt_of_lt_of_le hρ0 hr).le
    have hball₁ : ∀ i, Metric.ball x ρD ⊆ Metric.ball x (ρ₁ i * Real.exp (-(c₁ i * t))) := by
      intro i
      refine Metric.ball_subset_ball ?_
      rw [hρD]
      have hr : ρ ≤ ρ₁ i := (hρle i).trans (min_le_right _ _)
      have he : Real.exp (-(cT * t)) ≤ Real.exp (-(c₁ i * t)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (hcT i).2 ht))
      exact mul_le_mul hr he hexp0.le (lt_of_lt_of_le hρ0 hr).le
    have hLQan : AnalyticOnNhd ℂ LQ (Metric.ball x ρD) := (hyp i₀).1.mono (hball₀ i₀)
    have hLqan : AnalyticOnNhd ℂ Lq (Metric.ball x ρD) := (hyp i₀).2.1.mono (hball₀ i₀)
    have hLQb : ∀ y ∈ Metric.ball x ρD, ‖LQ y - LQ x‖ ≤ 1 / 64 :=
      fun y hy => (hyp i₀).2.2.1 y (hball₀ i₀ hy)
    have hLqb : ∀ y ∈ Metric.ball x ρD, ‖Lq y - Lq x‖ ≤ 1 / 64 :=
      fun y hy => (hyp i₀).2.2.2.1 y (hball₀ i₀ hy)
    have hfb : ∀ i, ∀ y ∈ Metric.ball x ρD, ‖f i y‖ ≤ M₁ i * Real.exp (C₁ i * t) :=
      fun i y hy => (hyp i).2.2.2.2.2.1 y (hball₁ i hy)
    have hεQ0 : 0 ≤ (∑ i, M₁ i * M₀ i) * Real.exp (CT * t) * δQ :=
      mul_nonneg (mul_nonneg hS0 (Real.exp_pos _).le) hδQ
    have hεq0 : 0 ≤ (∑ i, M₁ i * M₀ i) * Real.exp (CT * t) * δq :=
      mul_nonneg (mul_nonneg hS0 (Real.exp_pos _).le) hδq
    have hT : ∀ p ∈ Finset.Icc (⌊16 * (LQ x).re⌋ - 1) (⌊16 * (LQ x).re⌋ + 2),
        ∀ p' ∈ Finset.Icc (⌊16 * (Lq x).re⌋ - 1) (⌊16 * (Lq x).re⌋ + 2),
          AnalyticOnNhd ℂ (fun y => ∑ i, f i y * term i p p' y) (Metric.ball x ρD) ∧
          (∀ y ∈ Metric.ball x ρD,
            ‖(∑ i, f i y * term i p p' y) - ∑ i, f i y * term i ⌊16 * (LQ x).re⌋ p' y‖ ≤
              (∑ i, M₁ i * M₀ i) * Real.exp (CT * t) * δQ) ∧
          ∀ y ∈ Metric.ball x ρD,
            ‖(∑ i, f i y * term i p p' y) - ∑ i, f i y * term i p ⌊16 * (Lq x).re⌋ y‖ ≤
              (∑ i, M₁ i * M₀ i) * Real.exp (CT * t) * δq := by
      intro p hp p' hp'
      refine ⟨?_, ?_, ?_⟩
      · refine Finset.analyticOnNhd_fun_sum Finset.univ fun i _ => ?_
        exact (hyp i).2.2.2.2.1.mono (hball₁ i) |>.mul
          (((hyp i).2.2.2.2.2.2 p hp p' hp').1.mono (hball₀ i))
      · intro y hy
        refine (norm_sum_mul_sub_le_of_bounds (fun i => f i y) (fun i => term i p p' y)
          (fun i => term i ⌊16 * (LQ x).re⌋ p' y) _ _ (fun i => hfb i y hy)
          (fun i => ((hyp i).2.2.2.2.2.2 p hp p' hp').2.1 y (hball₀ i hy))
          (fun i => mul_nonneg (hM₁ i) (Real.exp_pos _).le)).trans ?_
        exact sum_exp_bound_le M₁ M₀ C₀ C₁ hM₁ hM₀ CT t δQ hCT ht hδQ
      · intro y hy
        refine (norm_sum_mul_sub_le_of_bounds (fun i => f i y) (fun i => term i p p' y)
          (fun i => term i p ⌊16 * (Lq x).re⌋ y) _ _ (fun i => hfb i y hy)
          (fun i => ((hyp i).2.2.2.2.2.2 p hp p' hp').2.2 y (hball₀ i hy))
          (fun i => mul_nonneg (hM₁ i) (Real.exp_pos _).le)).trans ?_
        exact sum_exp_bound_le M₁ M₀ C₀ C₁ hM₁ hM₀ CT t δq hCT ht hδq
    have hmain := hCD d LQ Lq (fun p p' y => ∑ i, f i y * term i p p' y) x ρD
      ((∑ i, M₁ i * M₀ i) * Real.exp (CT * t) * δQ)
      ((∑ i, M₁ i * M₀ i) * Real.exp (CT * t) * δq)
      hρD0 hρD1 hεQ0 hεq0 hLQan hLqan hLQb hLqb hT word hword c
    refine hmain.trans (le_of_eq ?_)
    subst hρD
    have h1 : Real.exp (-(cT * t)) = (Real.exp (cT * t))⁻¹ := Real.exp_neg _
    have h2 : Real.exp ((CT + ((N : ℝ) + 1) * cT) * t) =
        Real.exp (CT * t) * (Real.exp (cT * t)) ^ (N + 1) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have hρne : ρ ≠ 0 := hρ0.ne'
    have hEne : Real.exp (cT * t) ≠ 0 := (Real.exp_pos _).ne'
    rw [h1, h2, mul_pow, inv_pow]
    field_simp

end Hilbert16.AdditiveA
