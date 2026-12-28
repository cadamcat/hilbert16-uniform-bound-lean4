import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.AnalyticBallRealDerivatives
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BinWindowJetBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BinWindowProductGrowth
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RealPartBallDerivatives
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.LogNormAlgebra
/-! # Bin estimates for finite families of analytic products -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint

/-- Independent jets of the zero function vanish. -/
private lemma complexIndependentJet_const_zero {d : ℕ}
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

/-- On one moving analytic ball, Cauchy estimates and the bin-window jet
bound give an affine logarithmic majorant. The factor `exp(-c*t)` contributes
the linear term `N*c*t` after the logarithm. -/
private theorem logPlusNorm_of_uniformAnalyticBall
    (N : ℕ) (ρ M c C : ℝ) (hρ : 0 < ρ) (hM : 1 ≤ M) (hc : 0 ≤ c) (hC : 0 ≤ C) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (d : ℕ) (L : ComplexSpace d → ℂ)
        (term : ℤ → ComplexSpace d → ℂ) (x : ComplexSpace d) (t : ℝ), 0 ≤ t →
        AnalyticOnNhd ℂ L (Metric.ball x (ρ * Real.exp (-(c * t)))) →
        (∀ y ∈ Metric.ball x (ρ * Real.exp (-(c * t))), ‖L y - L x‖ ≤ 1) →
        (∀ p ∈ Finset.Icc (⌊(L x).re⌋ - 1) (⌊(L x).re⌋ + 2),
          AnalyticOnNhd ℂ (term p) (Metric.ball x (ρ * Real.exp (-(c * t)))) ∧
            ∀ y ∈ Metric.ball x (ρ * Real.exp (-(c * t))),
              ‖term p y‖ ≤ M * Real.exp (C * t)) →
        ∀ word : List (ComplexDerivativeSlot d), word.length ≤ N →
          logPlusNorm (complexIndependentJet word
            (fun y => ∑ᶠ p : ℤ, (binBump ((L y).re - p) : ℂ) * term p y) x) ≤
              A + B * t := by
  obtain ⟨Cj, hCj, hjet⟩ := binWindow_independentJet_bound N
  let D0 : ℝ := max 1 (2 * ((N : ℝ) + 1) / ρ)
  let F : ℝ := Cj * M * D0 ^ N
  let A : ℝ := Real.log (max 1 F)
  let B : ℝ := C + (N : ℝ) * c
  have hD0 : 1 ≤ D0 := le_max_left _ _
  have hA : 0 ≤ A := Real.log_nonneg (le_max_left (1 : ℝ) F)
  have hB : 0 ≤ B := add_nonneg hC (mul_nonneg (Nat.cast_nonneg _) hc)
  refine ⟨A, B, hA, hB, ?_⟩
  intro d L term x t ht hLana hmotion hterm word hw
  let R : ℝ := ρ * Real.exp (-(c * t))
  let U : Set (ComplexSpace d) := Metric.ball x R
  have hR : 0 < R := mul_pos hρ (Real.exp_pos _)
  let δ : ℝ := R / ((N : ℝ) + 1)
  have hδ : 0 < δ := div_pos hR (by positivity)
  let Menvel : ℝ := M * Real.exp (C * t)
  have hMenvel : 0 ≤ Menvel := mul_nonneg (by linarith) (Real.exp_nonneg _)
  let D : ℝ := D0 * Real.exp (c * t)
  have hD1 : 1 ≤ D :=
    one_le_mul_of_one_le_of_one_le hD0 (Real.one_le_exp (mul_nonneg hc ht))
  have hratio : 2 * ((N : ℝ) + 1) / R =
      (2 * ((N : ℝ) + 1) / ρ) * Real.exp (c * t) := by
    dsimp [R]
    rw [Real.exp_neg, div_eq_mul_inv, mul_inv, inv_inv]
    field_simp
  have h2eq : 2 / δ = 2 * ((N : ℝ) + 1) / R := by
    dsimp [δ]
    rw [div_div_eq_mul_div]
  have h2le : 2 / δ ≤ D := by
    rw [h2eq, hratio]
    dsimp [D, D0]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  have hxshrink (r : ℕ) (hr : r ≤ N) : x ∈ Metric.ball x (R - (r : ℝ) * δ) := by
    rw [Metric.mem_ball, dist_self]
    have hlt : (r : ℝ) < (N : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hr
    have hmul : (r : ℝ) * δ < R := by
      dsimp [δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith [mul_lt_mul_of_pos_right hlt hR]
    linarith
  have hder (p : ℤ) (hp : p ∈ Finset.Icc (⌊(L x).re⌋ - 1) (⌊(L x).re⌋ + 2))
      (r : ℕ) (hr : r ≤ N) :
      ‖iteratedFDeriv ℝ r (term p) x‖ ≤ Menvel * D ^ r := by
    have hcauchy := real_iteratedFDeriv_bound_of_analytic_ball
      (f := term p) (x := x) (R := R) (M := Menvel) (δ := δ)
      hMenvel hδ (hterm p hp).1 (hterm p hp).2 r (hxshrink r hr)
    refine hcauchy.trans (mul_le_mul_of_nonneg_left ?_ hMenvel)
    exact pow_le_pow_left₀ (div_nonneg (by norm_num) hδ.le) h2le r
  have hLder (r : ℕ) (hr1 : 1 ≤ r) (hrN : r ≤ N) :
      ‖iteratedFDeriv ℝ r (fun y => (L y).re) x‖ ≤ D ^ r := by
    have hrp := realPart_iteratedFDeriv_bound_of_analytic_ball
      (f := L) (x := x) (R := R) (M := (1 : ℝ)) hR zero_le_one hLana hmotion N r hr1 hrN
    refine hrp.trans ?_
    rw [one_mul, ← h2eq]
    exact pow_le_pow_left₀ (div_nonneg (by norm_num) hδ.le) h2le r
  have hLcd : ContDiffOn ℝ (⊤ : ℕ∞) L U :=
    ((hLana.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace).of_le le_top
  have hLre : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (L y).re) U :=
    Complex.reCLM.contDiff.comp_contDiffOn hLcd
  have hterm_cd (p : ℤ) (hp : p ∈ Finset.Icc (⌊(L x).re⌋ - 1) (⌊(L x).re⌋ + 2)) :
      ContDiffOn ℝ (⊤ : ℕ∞) (term p) U :=
    ((((hterm p hp).1).restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace).of_le le_top
  have hnorm := hjet d U (fun y => (L y).re) term x Menvel D
    Metric.isOpen_ball (Metric.mem_ball_self hR) hLre hMenvel hD1 hLder
    (fun p hp => ⟨hterm_cd p hp, hder p hp⟩) word hw
  have hpowD : D ^ N = D0 ^ N * Real.exp ((N : ℝ) * c * t) := by
    dsimp [D]
    -- `exp (↑N * (c * t)) = exp (c * t) ^ N`, then associate the exponent.
    rw [mul_pow, ← Real.exp_nat_mul (c * t) N, ← mul_assoc]
  have hprod : Cj * Menvel * D ^ N = F * Real.exp (B * t) := by
    rw [hpowD]
    dsimp [Menvel, F, B]
    calc
      Cj * (M * Real.exp (C * t)) * (D0 ^ N * Real.exp ((N : ℝ) * c * t))
          = (Cj * M * D0 ^ N) * (Real.exp (C * t) * Real.exp ((N : ℝ) * c * t)) := by ring
      _ = (Cj * M * D0 ^ N) * Real.exp (C * t + (N : ℝ) * c * t) := by rw [← Real.exp_add]
      _ = F * Real.exp (B * t) := by
          dsimp [F, B]
          rw [← add_mul]
  let maj : ℝ := max 1 F * Real.exp (B * t)
  have hmaj1 : 1 ≤ maj :=
    one_le_mul_of_one_le_of_one_le (le_max_left (1 : ℝ) F)
      (Real.one_le_exp (mul_nonneg hB ht))
  have hnorm_maj : ‖complexIndependentJet word
      (fun y => ∑ᶠ p : ℤ, (binBump ((L y).re - p) : ℂ) * term p y) x‖ ≤ maj := by
    refine hnorm.trans ?_
    rw [hprod]
    exact mul_le_mul_of_nonneg_right (le_max_right 1 F) (Real.exp_nonneg _)
  have hlogeq : Real.log maj = A + B * t := by
    dsimp [maj, A]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
  rw [logPlusNorm]
  exact (Real.log_le_log (by positivity) (max_le hmaj1 hnorm_maj)).trans_eq hlogeq

/-- Intersect the finitely many balls using the minimum of their radii
and the maximum of their decay rates. Bound the finite sum of products
by `M * exp (C*t)`, with `M = max 1 (sum i, M₀ i * M₁ i)` and
`C` the maximum of the sums `C₀ i + C₁ i`. Apply
`binWindow_logPlusNorm_bound_of_analytic_balls`. For a nonempty index
type any member supplies the analytic bin coordinate and its motion
bound on the common ball; for an empty type the function is zero.
Source: `06-additive.tex:1436–1450,1534–1550`;
`07-regular.tex:459–477`; `04-calculus.tex:280–313`. -/
theorem binWindow_finite_product_logPlusNorm_bound
    {ι : Type} [Fintype ι] (N : ℕ)
    (ρ₀ ρ₁ M₀ M₁ c₀ c₁ C₀ C₁ : ι → ℝ)
    (hρ₀ : ∀ i, 0 < ρ₀ i) (hρ₁ : ∀ i, 0 < ρ₁ i)
    (hM₀ : ∀ i, 1 ≤ M₀ i) (hM₁ : ∀ i, 1 ≤ M₁ i)
    (hc₀ : ∀ i, 0 ≤ c₀ i) (hc₁ : ∀ i, 0 ≤ c₁ i)
    (hC₀ : ∀ i, 0 ≤ C₀ i) (hC₁ : ∀ i, 0 ≤ C₁ i) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (d : ℕ) (L : ComplexSpace d → ℂ)
        (f : ι → ComplexSpace d → ℂ)
        (term : ι → ℤ → ComplexSpace d → ℂ)
        (x : ComplexSpace d) (t : ℝ), 0 ≤ t →
        (∀ i, AnalyticOnNhd ℂ L (Metric.ball x (ρ₀ i * Real.exp (-(c₀ i * t)))) ∧
          (∀ y ∈ Metric.ball x (ρ₀ i * Real.exp (-(c₀ i * t))),
            ‖L y - L x‖ ≤ 1) ∧
          AnalyticOnNhd ℂ (f i) (Metric.ball x (ρ₁ i * Real.exp (-(c₁ i * t)))) ∧
          (∀ y ∈ Metric.ball x (ρ₁ i * Real.exp (-(c₁ i * t))),
            ‖f i y‖ ≤ M₁ i * Real.exp (C₁ i * t)) ∧
          ∀ p ∈ Finset.Icc (⌊(L x).re⌋ - 1) (⌊(L x).re⌋ + 2),
            AnalyticOnNhd ℂ (term i p)
              (Metric.ball x (ρ₀ i * Real.exp (-(c₀ i * t)))) ∧
            ∀ y ∈ Metric.ball x (ρ₀ i * Real.exp (-(c₀ i * t))),
              ‖term i p y‖ ≤ M₀ i * Real.exp (C₀ i * t)) →
        ∀ word : List (ComplexDerivativeSlot d), word.length ≤ N →
          logPlusNorm (complexIndependentJet word
            (fun y => ∑ᶠ p : ℤ, (binBump ((L y).re - p) : ℂ) *
              ∑ i : ι, f i y * term i p y) x) ≤ A + B * t := by
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    have : IsEmpty ι := hι
    refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
    intro d L f term x t _ht _h word _hw
    have hsum (y : ComplexSpace d) (p : ℤ) : ∑ i : ι, f i y * term i p y = 0 := by
      simp [Finset.univ_eq_empty]
    have hfun : (fun y => ∑ᶠ p : ℤ, (binBump ((L y).re - p) : ℂ) *
        ∑ i : ι, f i y * term i p y) = fun _ => (0 : ℂ) := by
      funext y
      refine finsum_eq_zero_of_forall_eq_zero ?_
      intro p
      rw [hsum y p, mul_zero]
    rw [hfun, complexIndependentJet_const_zero, logPlusNorm, norm_zero,
      max_eq_left (by norm_num : (0 : ℝ) ≤ 1), Real.log_one]
    simp
  | inr hι =>
    have : Nonempty ι := hι
    let ρpair (i : ι) : ℝ := min (ρ₀ i) (ρ₁ i)
    let ρmin : ℝ := Finset.univ.inf' Finset.univ_nonempty ρpair
    have hρmin : 0 < ρmin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun i _ => lt_min (hρ₀ i) (hρ₁ i))
    let ρ : ℝ := min 1 ρmin
    have hρ : 0 < ρ := lt_min one_pos hρmin
    have hρ_le₀ (i : ι) : ρ ≤ ρ₀ i :=
      (min_le_right _ _).trans
        ((Finset.inf'_le ρpair (Finset.mem_univ i)).trans (min_le_left _ _))
    have hρ_le₁ (i : ι) : ρ ≤ ρ₁ i :=
      (min_le_right _ _).trans
        ((Finset.inf'_le ρpair (Finset.mem_univ i)).trans (min_le_right _ _))
    let cpair (i : ι) : ℝ := max (c₀ i) (c₁ i)
    let cmax : ℝ := Finset.univ.sup' Finset.univ_nonempty cpair
    let c : ℝ := max 0 cmax
    have hc : 0 ≤ c := le_max_left _ _
    have hc₀le (i : ι) : c₀ i ≤ c :=
      (le_max_left _ _).trans
        ((Finset.le_sup' cpair (Finset.mem_univ i)).trans (le_max_right _ _))
    have hc₁le (i : ι) : c₁ i ≤ c :=
      (le_max_right _ _).trans
        ((Finset.le_sup' cpair (Finset.mem_univ i)).trans (le_max_right _ _))
    let Cpair (i : ι) : ℝ := C₀ i + C₁ i
    let Cmax : ℝ := Finset.univ.sup' Finset.univ_nonempty Cpair
    let C : ℝ := max 0 Cmax
    have hC : 0 ≤ C := le_max_left _ _
    have hCsum (i : ι) : C₀ i + C₁ i ≤ C :=
      (Finset.le_sup' Cpair (Finset.mem_univ i)).trans (le_max_right _ _)
    let M : ℝ := max 1 (∑ i : ι, M₀ i * M₁ i)
    have hM : 1 ≤ M := le_max_left _ _
    obtain ⟨A, B, hA, hB, huse⟩ :=
      logPlusNorm_of_uniformAnalyticBall N ρ M c C hρ hM hc hC
    refine ⟨A, B, hA, hB, ?_⟩
    intro d L f term x t ht h word hw
    let R : ℝ := ρ * Real.exp (-(c * t))
    let U : Set (ComplexSpace d) := Metric.ball x R
    have hsub₀ (i : ι) : U ⊆ Metric.ball x (ρ₀ i * Real.exp (-(c₀ i * t))) := by
      refine Metric.ball_subset_ball ?_
      exact mul_le_mul (hρ_le₀ i)
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (hc₀le i) ht)))
        (Real.exp_nonneg _) (hρ₀ i).le
    have hsub₁ (i : ι) : U ⊆ Metric.ball x (ρ₁ i * Real.exp (-(c₁ i * t))) := by
      refine Metric.ball_subset_ball ?_
      exact mul_le_mul (hρ_le₁ i)
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (hc₁le i) ht)))
        (Real.exp_nonneg _) (hρ₁ i).le
    let i0 : ι := Classical.choice hι
    have hLana : AnalyticOnNhd ℂ L U := (h i0).1.mono (hsub₀ i0)
    have hmotion : ∀ y ∈ U, ‖L y - L x‖ ≤ 1 :=
      fun y hy => (h i0).2.1 y ((hsub₀ i0) hy)
    let g : ℤ → ComplexSpace d → ℂ := fun p y => ∑ i : ι, f i y * term i p y
    let window : Finset ℤ := Finset.Icc (⌊(L x).re⌋ - 1) (⌊(L x).re⌋ + 2)
    have hg_an (p : ℤ) (hp : p ∈ window) : AnalyticOnNhd ℂ (g p) U := by
      have heq : g p = ∑ i : ι, fun y => f i y * term i p y := by
        funext y
        simp [g, Finset.sum_apply]
      rw [heq]
      refine Finset.univ.analyticOnNhd_sum ?_
      intro i _hi
      exact (((h i).2.2.1).mono (hsub₁ i)).mul
        ((((h i).2.2.2.2 p hp).1).mono (hsub₀ i))
    have hg_bd (p : ℤ) (hp : p ∈ window) (y : ComplexSpace d) (hy : y ∈ U) :
        ‖g p y‖ ≤ M * Real.exp (C * t) := by
      dsimp [g]
      have hterm_le (i : ι) :
          ‖f i y * term i p y‖ ≤ (M₀ i * M₁ i) * Real.exp (C * t) := by
        calc
          ‖f i y * term i p y‖ = ‖f i y‖ * ‖term i p y‖ := norm_mul _ _
          _ ≤ (M₁ i * Real.exp (C₁ i * t)) * (M₀ i * Real.exp (C₀ i * t)) :=
              mul_le_mul ((h i).2.2.2.1 y ((hsub₁ i) hy))
                (((h i).2.2.2.2 p hp).2 y ((hsub₀ i) hy))
                (norm_nonneg _)
                (mul_nonneg (zero_le_one.trans (hM₁ i)) (Real.exp_nonneg _))
          _ = (M₀ i * M₁ i) * (Real.exp (C₁ i * t) * Real.exp (C₀ i * t)) := by
              ring
          _ = (M₀ i * M₁ i) * Real.exp (C₁ i * t + C₀ i * t) := by
              rw [Real.exp_add]
          _ = (M₀ i * M₁ i) * Real.exp ((C₀ i + C₁ i) * t) := by
              rw [show C₁ i * t + C₀ i * t = (C₀ i + C₁ i) * t by
                rw [add_comm, ← add_mul]]
          _ ≤ (M₀ i * M₁ i) * Real.exp (C * t) :=
              mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hCsum i) ht))
                (mul_nonneg (zero_le_one.trans (hM₀ i)) (zero_le_one.trans (hM₁ i)))
      refine (norm_sum_le Finset.univ (fun i => f i y * term i p y)).trans ?_
      refine (Finset.sum_le_sum (fun i _hi => hterm_le i)).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (le_max_right (1 : ℝ) (∑ i : ι, M₀ i * M₁ i)) (Real.exp_nonneg _)
    simpa [g, window, U, R] using
      huse d L g x t ht hLana hmotion (fun p hp => ⟨hg_an p hp, hg_bd p hp⟩) word hw

end Hilbert16.AdditiveA
