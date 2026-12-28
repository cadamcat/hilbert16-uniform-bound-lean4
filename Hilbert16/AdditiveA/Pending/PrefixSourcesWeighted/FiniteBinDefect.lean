import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.BinWindowDefect
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
/-! # Independent defects of bin-weighted finite sums of products -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint

/-- Independent jets of the zero function vanish. -/
private lemma complexIndependentJet_zero_fun {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (fun _ : ComplexSpace d => (0 : ℂ)) = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨j, imag⟩ := hd
    funext x
    show fderiv ℝ (complexIndependentJet tl (fun _ : ComplexSpace d => (0 : ℂ))) x _ = 0
    rw [ih, fderiv_fun_const]
    rfl

/-- The independent defect of a bin-weighted finite sum of products `∑_i f_i · term_{i,p}` is at most
`A e^{B t} δ` when the factors live on moving analytic balls of radius `ρ e^{-c t}`, the `f_i` are bounded
by `M₁ e^{C₁ t}` and the differences of the active terms by `M₀ e^{C₀ t} δ`.

Proof sketch (the pattern of `binWindow_finite_product_logPlusNorm_bound`,
`PrefixColumnStructure/FiniteBinGrowth.lean:145`). Empty `ι`: the function is `0`. Otherwise take
`ρ := min 1 (inf_i min (ρ₀ i) (ρ₁ i))`, `c := sup_i max (c₀ i) (c₁ i)`, the ball `B := ball x (ρ e^{-c t})`
(inside every ball of the hypotheses), `T p := ∑_i f_i · term_{i,p}` (analytic on `B`), and
`‖T p − T p₀‖ ≤ ∑_i M₁ i M₀ i e^{(C₁ i + C₀ i) t} δ ≤ (∑_i M₁ i M₀ i) e^{C t} δ` with `C := sup_i (C₀ i + C₁ i)`.
Apply `binWindow_defect_bound N` (`BinWindowDefect.lean`) on `B` (radius `≤ 1`): the defect is at most
`C' (∑ M₁ M₀) e^{C t} δ / (ρ e^{-c t})^{N+1}`; take `A := C' (∑ M₁ M₀)/ρ^{N+1}`, `B := C + (N + 1) c`.
Source: `06-additive.tex:1436–1460,1534–1550`. -/
theorem binWindow_finite_product_defect_bound {ι : Type} [Fintype ι] (N : ℕ)
    (ρ₀ ρ₁ M₀ M₁ c₀ c₁ C₀ C₁ : ι → ℝ)
    (hρ₀ : ∀ i, 0 < ρ₀ i) (hρ₁ : ∀ i, 0 < ρ₁ i)
    (hM₀ : ∀ i, 0 ≤ M₀ i) (hM₁ : ∀ i, 0 ≤ M₁ i)
    (hc₀ : ∀ i, 0 ≤ c₀ i) (hc₁ : ∀ i, 0 ≤ c₁ i)
    (hC₀ : ∀ i, 0 ≤ C₀ i) (hC₁ : ∀ i, 0 ≤ C₁ i) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (d : ℕ) (Lc : ComplexSpace d → ℂ)
        (f : ι → ComplexSpace d → ℂ)
        (term : ι → ℤ → ComplexSpace d → ℂ)
        (x : ComplexSpace d) (t δ : ℝ), 0 ≤ t → 0 ≤ δ →
        (∀ i, AnalyticOnNhd ℂ Lc (Metric.ball x (ρ₀ i * Real.exp (-(c₀ i * t)))) ∧
          (∀ y ∈ Metric.ball x (ρ₀ i * Real.exp (-(c₀ i * t))), ‖Lc y - Lc x‖ ≤ 1 / 64) ∧
          AnalyticOnNhd ℂ (f i) (Metric.ball x (ρ₁ i * Real.exp (-(c₁ i * t)))) ∧
          (∀ y ∈ Metric.ball x (ρ₁ i * Real.exp (-(c₁ i * t))),
            ‖f i y‖ ≤ M₁ i * Real.exp (C₁ i * t)) ∧
          ∀ p ∈ Finset.Icc (⌊16 * (Lc x).re⌋ - 1) (⌊16 * (Lc x).re⌋ + 2),
            AnalyticOnNhd ℂ (term i p) (Metric.ball x (ρ₀ i * Real.exp (-(c₀ i * t)))) ∧
            ∀ y ∈ Metric.ball x (ρ₀ i * Real.exp (-(c₀ i * t))),
              ‖term i p y - term i ⌊16 * (Lc x).re⌋ y‖ ≤ M₀ i * Real.exp (C₀ i * t) * δ) →
        ∀ word : List (ComplexDerivativeSlot d), word.length ≤ N → ∀ c : Fin d,
          ‖complexIndependentJet ((c, true) :: word)
              (fun y => ∑ᶠ p : ℤ, (binBump (16 * (Lc y).re - p) : ℂ) *
                ∑ i : ι, f i y * term i p y) x -
            Complex.I * complexIndependentJet ((c, false) :: word)
              (fun y => ∑ᶠ p : ℤ, (binBump (16 * (Lc y).re - p) : ℂ) *
                ∑ i : ι, f i y * term i p y) x‖ ≤ A * Real.exp (B * t) * δ := by
  obtain ⟨C', hC'0, hC'⟩ := binWindow_defect_bound N
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    have : IsEmpty ι := hι
    refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
    intro d Lc f term x t δ _ht _hδ _h word _hw c
    have hsum (y : ComplexSpace d) (p : ℤ) : ∑ i : ι, f i y * term i p y = 0 := by
      simp [Finset.univ_eq_empty]
    have hfun : (fun y => ∑ᶠ p : ℤ, (binBump (16 * (Lc y).re - p) : ℂ) *
        ∑ i : ι, f i y * term i p y) = fun _ => (0 : ℂ) := by
      funext y
      refine finsum_eq_zero_of_forall_eq_zero ?_
      intro p
      rw [hsum y p, mul_zero]
    rw [hfun]
    simp only [complexIndependentJet_zero_fun]
    simp
  | inr hι =>
    have : Nonempty ι := hι
    obtain ⟨i₀⟩ := this
    -- common radius of the balls
    let ρpair : ι → ℝ := fun i => min (ρ₀ i) (ρ₁ i)
    let ρmin : ℝ := Finset.univ.inf' Finset.univ_nonempty ρpair
    have hρmin : 0 < ρmin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun i _ => lt_min (hρ₀ i) (hρ₁ i))
    obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min 1 ρmin := ⟨_, rfl⟩
    have hρ : 0 < ρ := by rw [hρdef]; exact lt_min one_pos hρmin
    have hρne : ρ ≠ 0 := hρ.ne'
    have hρ_one : ρ ≤ 1 := by rw [hρdef]; exact min_le_left _ _
    have hρ_le₀ (i : ι) : ρ ≤ ρ₀ i := by
      rw [hρdef]
      exact (min_le_right _ _).trans
        ((Finset.inf'_le ρpair (Finset.mem_univ i)).trans (min_le_left _ _))
    have hρ_le₁ (i : ι) : ρ ≤ ρ₁ i := by
      rw [hρdef]
      exact (min_le_right _ _).trans
        ((Finset.inf'_le ρpair (Finset.mem_univ i)).trans (min_le_right _ _))
    -- summed decay rates and growth constants
    obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = ∑ i, (c₀ i + c₁ i) := ⟨_, rfl⟩
    obtain ⟨CR, hCR⟩ : ∃ CR : ℝ, CR = ∑ i, (C₀ i + C₁ i) := ⟨_, rfl⟩
    obtain ⟨SM, hSM⟩ : ∃ SM : ℝ, SM = ∑ i, M₁ i * M₀ i := ⟨_, rfl⟩
    have hcc0 : 0 ≤ cc := by
      rw [hcc]; exact Finset.sum_nonneg fun i _ => add_nonneg (hc₀ i) (hc₁ i)
    have hCR0 : 0 ≤ CR := by
      rw [hCR]; exact Finset.sum_nonneg fun i _ => add_nonneg (hC₀ i) (hC₁ i)
    have hSM0 : 0 ≤ SM := by
      rw [hSM]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hM₁ i) (hM₀ i)
    have hc_le₀ (i : ι) : c₀ i ≤ cc := by
      have h1 : c₀ i + c₁ i ≤ ∑ j, (c₀ j + c₁ j) :=
        Finset.single_le_sum (f := fun j => c₀ j + c₁ j)
          (fun j _ => add_nonneg (hc₀ j) (hc₁ j)) (Finset.mem_univ i)
      rw [hcc]; linarith [hc₁ i]
    have hc_le₁ (i : ι) : c₁ i ≤ cc := by
      have h1 : c₀ i + c₁ i ≤ ∑ j, (c₀ j + c₁ j) :=
        Finset.single_le_sum (f := fun j => c₀ j + c₁ j)
          (fun j _ => add_nonneg (hc₀ j) (hc₁ j)) (Finset.mem_univ i)
      rw [hcc]; linarith [hc₀ i]
    have hCR_le (i : ι) : C₀ i + C₁ i ≤ CR := by
      rw [hCR]
      exact Finset.single_le_sum (f := fun j => C₀ j + C₁ j)
        (fun j _ => add_nonneg (hC₀ j) (hC₁ j)) (Finset.mem_univ i)
    refine ⟨C' * SM / ρ ^ (N + 1), CR + ((N : ℝ) + 1) * cc,
      div_nonneg (mul_nonneg hC'0 hSM0) (pow_nonneg hρ.le _),
      add_nonneg hCR0 (mul_nonneg (by positivity) hcc0), ?_⟩
    intro d Lc f term x t δ ht hδ h word hw c
    -- the common ball
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ρ * Real.exp (-(cc * t)) := ⟨_, rfl⟩
    have hr0 : 0 < r := by rw [hr]; exact mul_pos hρ (Real.exp_pos _)
    have hr1 : r ≤ 1 := by
      rw [hr]
      have hexp1 : Real.exp (-(cc * t)) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg hcc0 ht))
      calc ρ * Real.exp (-(cc * t)) ≤ 1 * 1 :=
            mul_le_mul hρ_one hexp1 (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    have hr₀ (i : ι) : r ≤ ρ₀ i * Real.exp (-(c₀ i * t)) := by
      rw [hr]
      refine mul_le_mul (hρ_le₀ i) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (hρ₀ i).le
      have := mul_le_mul_of_nonneg_right (hc_le₀ i) ht
      linarith
    have hr₁ (i : ι) : r ≤ ρ₁ i * Real.exp (-(c₁ i * t)) := by
      rw [hr]
      refine mul_le_mul (hρ_le₁ i) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (hρ₁ i).le
      have := mul_le_mul_of_nonneg_right (hc_le₁ i) ht
      linarith
    obtain ⟨hL₁, hL₂, -, -, -⟩ := h i₀
    have hLc_an : AnalyticOnNhd ℂ Lc (Metric.ball x r) :=
      hL₁.mono (Metric.ball_subset_ball (hr₀ i₀))
    have hLc_bd : ∀ y ∈ Metric.ball x r, ‖Lc y - Lc x‖ ≤ 1 / 64 :=
      fun y hy => hL₂ y (Metric.ball_subset_ball (hr₀ i₀) hy)
    -- the bin-weighted terms on the common ball
    have hT : ∀ p ∈ Finset.Icc (⌊16 * (Lc x).re⌋ - 1) (⌊16 * (Lc x).re⌋ + 2),
        AnalyticOnNhd ℂ (fun y => ∑ i : ι, f i y * term i p y) (Metric.ball x r) ∧
          ∀ y ∈ Metric.ball x r,
            ‖(∑ i : ι, f i y * term i p y) - ∑ i : ι, f i y * term i ⌊16 * (Lc x).re⌋ y‖ ≤
              SM * Real.exp (CR * t) * δ := by
      intro p hp
      refine ⟨?_, ?_⟩
      · intro y hy
        have hsumfun : (fun z => ∑ i : ι, f i z * term i p z) =
            ∑ i : ι, (fun z => f i z * term i p z) := by
          funext z
          simp [Finset.sum_apply]
        rw [hsumfun]
        apply Finset.analyticAt_sum
        intro i _
        exact (((h i).2.2.1.mono (Metric.ball_subset_ball (hr₁ i))) y hy).mul
          ((((h i).2.2.2.2 p hp).1.mono (Metric.ball_subset_ball (hr₀ i))) y hy)
      · intro y hy
        rw [← Finset.sum_sub_distrib]
        calc ‖∑ i : ι, (f i y * term i p y - f i y * term i ⌊16 * (Lc x).re⌋ y)‖
            ≤ ∑ i : ι, ‖f i y * term i p y - f i y * term i ⌊16 * (Lc x).re⌋ y‖ :=
              norm_sum_le _ _
          _ ≤ ∑ i : ι, M₁ i * M₀ i * (Real.exp (CR * t) * δ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [← mul_sub, norm_mul]
              have hf_bd : ‖f i y‖ ≤ M₁ i * Real.exp (C₁ i * t) :=
                (h i).2.2.2.1 y (Metric.ball_subset_ball (hr₁ i) hy)
              have hd_bd : ‖term i p y - term i ⌊16 * (Lc x).re⌋ y‖ ≤
                  M₀ i * Real.exp (C₀ i * t) * δ :=
                ((h i).2.2.2.2 p hp).2 y (Metric.ball_subset_ball (hr₀ i) hy)
              have hexp : Real.exp (C₁ i * t) * Real.exp (C₀ i * t) ≤ Real.exp (CR * t) := by
                rw [← Real.exp_add]
                refine Real.exp_le_exp.mpr ?_
                have := mul_le_mul_of_nonneg_right (hCR_le i) ht
                rw [add_mul] at this
                linarith
              calc ‖f i y‖ * ‖term i p y - term i ⌊16 * (Lc x).re⌋ y‖
                  ≤ (M₁ i * Real.exp (C₁ i * t)) * (M₀ i * Real.exp (C₀ i * t) * δ) :=
                    mul_le_mul hf_bd hd_bd (norm_nonneg _)
                      (mul_nonneg (hM₁ i) (Real.exp_pos _).le)
                _ = M₁ i * M₀ i * (Real.exp (C₁ i * t) * Real.exp (C₀ i * t)) * δ := by ring
                _ ≤ M₁ i * M₀ i * Real.exp (CR * t) * δ :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hexp (mul_nonneg (hM₁ i) (hM₀ i))) hδ
                _ = M₁ i * M₀ i * (Real.exp (CR * t) * δ) := by ring
          _ = SM * (Real.exp (CR * t) * δ) := by rw [hSM, Finset.sum_mul]
          _ = SM * Real.exp (CR * t) * δ := by ring
    have hbd := hC' d Lc (fun p y => ∑ i : ι, f i y * term i p y) x r
      (SM * Real.exp (CR * t) * δ) hr0 hr1 (mul_nonneg (mul_nonneg hSM0 (Real.exp_pos _).le) hδ)
      hLc_an hLc_bd hT word hw c
    have hexpB : Real.exp ((CR + ((N : ℝ) + 1) * cc) * t) =
        Real.exp (CR * t) * Real.exp (cc * t) ^ (N + 1) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have hEq : C' * (SM * Real.exp (CR * t) * δ) / r ^ (N + 1) =
        C' * SM / ρ ^ (N + 1) * Real.exp ((CR + ((N : ℝ) + 1) * cc) * t) * δ := by
      rw [hexpB, hr, mul_pow, Real.exp_neg, inv_pow]
      field_simp
    exact hbd.trans (le_of_eq hEq)

end Hilbert16.AdditiveA
