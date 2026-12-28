import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixBallPointMotion
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Analytic bounds for shifted ordinary factors -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The ordinary part of a complex independent point is 1-Lipschitz for the sup norm. -/
private theorem shiftedOrd_ordinary_sub_le (x y : ComplexSpace (n + k)) :
    ‖complexOrdinaryPart x - complexOrdinaryPart y‖ ≤ ‖x - y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    norm_le_pi_norm (x - y) (Fin.castAdd k i)

/-- Each free coordinate is bounded by the norm of the complex difference. -/
private theorem shiftedOrd_free_sub_le (x y : ComplexSpace (n + k)) (i : Fin k) :
    ‖complexFreePart x i - complexFreePart y i‖ ≤ ‖x - y‖ :=
  norm_le_pi_norm (x - y) (Fin.natAdd n i)

/-- The quadrupled complex ordinary ball of the additive ordinary radius lies in the
domain of the additive chart extension. -/
private theorem shiftedOrd_four_ball_subset_domain (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) :
    Metric.ball (complexify b) (4 * additiveOrdRadius X G) ⊆
      (additiveChartExtension G).domain := by
  intro w hw
  have hbox : w ∈ additiveBoxRoom X (additiveChartData G) :=
    (ball_four_additiveOrdRadius_subset X G hw).1
  exact hbox.1.1.1.1

/-- The shift monomial is bounded by `exp (S (t + 1))`, where `S = ∑ |ν l|`, when the
retained real parts are at most `t` at the base point and the scales move by at most one. -/
private theorem shiftedOrd_shift_norm_le (E : FlagChartExtension D) (j : ℕ) (ν : Space m)
    {x₀ x : ComplexSpace (n + k)} {t : ℝ} (ht : 0 ≤ t)
    (hre : ∀ l : Fin m, j ≤ l.val → |(flagScales E x₀ l).re| ≤ t)
    (hmot : ∀ l : Fin m, j ≤ l.val → ‖flagScales E x l - flagScales E x₀ l‖ ≤ 1) :
    ‖flagShiftFrom E j ν x‖ ≤ Real.exp ((∑ l : Fin m, |ν l|) * (t + 1)) := by
  unfold flagShiftFrom
  rw [Complex.norm_exp, Real.exp_le_exp, Complex.neg_re, Complex.re_sum,
    ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  by_cases hjl : j ≤ l.val
  · rw [if_pos hjl, Complex.re_ofReal_mul]
    have hd : |(flagScales E x l - flagScales E x₀ l).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (hmot l hjl)
    have hs : |(flagScales E x l).re| ≤ t + 1 := by
      have e : (flagScales E x l).re =
          (flagScales E x₀ l).re + (flagScales E x l - flagScales E x₀ l).re := by
        rw [Complex.sub_re]; ring
      rw [e]
      exact (abs_add_le _ _).trans (by linarith [hre l hjl])
    calc -(ν l * (flagScales E x l).re) ≤ |ν l * (flagScales E x l).re| := neg_le_abs _
      _ = |ν l| * |(flagScales E x l).re| := abs_mul _ _
      _ ≤ |ν l| * (t + 1) := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  · rw [if_neg hjl, Complex.zero_re, neg_zero]
    exact mul_nonneg (abs_nonneg _) (by linarith)

/-- Scales from node `j` on move by at most one when the ordinary part moves inside the
Lipschitz ball `U` and the displacement is small in the sense of `hsmall`. Uses the
perturbation estimate for the triangular scale system. -/
private theorem shiftedOrd_scale_motion (E : FlagChartExtension D) (j : ℕ) {L t Sc : ℝ}
    {U : Set (ComplexSpace n)} {x₀ x : ComplexSpace (n + k)}
    (hL : 0 ≤ L) (ht : 0 ≤ t) (hSc : Sc = ∑ u : Fin m, ∑ l : Fin m, |F.coefficient u l|)
    (hbg : ∀ w₀ w : ComplexSpace n, w₀ ∈ U → w ∈ U → ∀ l : Fin m,
      ‖E.background w l - E.background w₀ l‖ ≤ L * ‖w - w₀‖)
    (hx₀ : complexOrdinaryPart x₀ ∈ U) (hx : complexOrdinaryPart x ∈ U)
    (hsc : ∀ l : Fin m, j ≤ l.val → ‖flagScales E x₀ l‖ ≤ Real.exp t)
    (hsmall : (L + 1) * ‖x - x₀‖ * (4 * (1 + Sc) * Real.exp t) ^ m ≤ 1) :
    ∀ l : Fin m, j ≤ l.val → ‖flagScales E x l - flagScales E x₀ l‖ ≤ 1 := by
  intro l hjl
  subst hSc
  by_cases hjm : j < m
  · let jF : Fin m := ⟨j, hjm⟩
    have hjF : ∀ l' : Fin m, jF ≤ l' ↔ j ≤ l'.val := fun l' => Fin.le_iff_val_le_val
    have hδ0 : 0 ≤ (L + 1) * ‖x - x₀‖ := mul_nonneg (by linarith) (norm_nonneg _)
    have hB : ∀ l' : Fin m, ‖E.background (complexOrdinaryPart x) l' -
        E.background (complexOrdinaryPart x₀) l'‖ ≤ (L + 1) * ‖x - x₀‖ := by
      intro l'
      calc ‖E.background (complexOrdinaryPart x) l' -
            E.background (complexOrdinaryPart x₀) l'‖
          ≤ L * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ := hbg _ _ hx₀ hx l'
        _ ≤ L * ‖x - x₀‖ := mul_le_mul_of_nonneg_left (shiftedOrd_ordinary_sub_le x x₀) hL
        _ ≤ (L + 1) * ‖x - x₀‖ := by nlinarith [norm_nonneg (x - x₀)]
    have hX : ∀ i : Fin k, jF ≤ F.freeNode i →
        ‖complexFreePart x i - complexFreePart x₀ i‖ ≤ (L + 1) * ‖x - x₀‖ := fun i _ =>
      (shiftedOrd_free_sub_le x x₀ i).trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
    have hZ : ∀ l' : Fin m, jF ≤ l' →
        ‖flagScaleVector F (E.background (complexOrdinaryPart x₀)) (complexFreePart x₀) l'‖
          ≤ Real.exp t :=
      fun l' hl' => hsc l' ((hjF l').mp hl')
    have key := flagScaleVector_perturb_local (F := F) jF
      (B := E.background (complexOrdinaryPart x₀))
      (B' := E.background (complexOrdinaryPart x))
      (X_free := complexFreePart x₀) (X_free' := complexFreePart x)
      (W := Real.exp t) (δ' := (L + 1) * ‖x - x₀‖)
      (Real.one_le_exp ht) hδ0 hZ hB hX hsmall
    exact (key l ((hjF l).mpr hjl)).trans hsmall
  · exact absurd hjl (by have := l.isLt; omega)

/-- Bound `f` on the compact ordinary closed ball of radius `3ρ₀/2`, which
lies in `additiveGeomOrdDomain X G`. Take the motion constant `C₀` from
`additiveGeom_point_motion`, radius factor `C₀^(-(m+1))`, and exponent `m+1`.
On that moving ball every retained scale changes by at most one, so the
shift has norm at most `exp(S*(t+1))`, where `S = sum l, |ν l|`.
Multiply by the compact bound for `f`, enlarging the constant to at least
one. Analyticity follows from `analyticAt_flagShiftFrom_local` and ordinary
composition. Source: `06-additive.tex:1211–1252,1436–1450,1534–1550`;
`07-regular.tex:528–557`; `04-calculus.tex:280–313`. -/
theorem shiftedOrdinary_exists_analytic_ball_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (j : ℕ) (ν : Space m) (f : ComplexSpace n → ℂ)
    (hf : AnalyticOnNhd ℂ f (additiveGeomOrdDomain X G)) :
    ∃ ρ c M C : ℝ, 0 < ρ ∧ 0 ≤ c ∧ 1 ≤ M ∧ 0 ≤ C ∧
      ∀ x₀ : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val →
          |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        AnalyticOnNhd ℂ
          (fun x => flagShiftFrom (additiveChartExtension G) j ν x *
            f (complexOrdinaryPart x))
          (Metric.ball x₀ (ρ * Real.exp (-(c * t)))) ∧
        ∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
          ‖flagShiftFrom (additiveChartExtension G) j ν x *
            f (complexOrdinaryPart x)‖ ≤ M * Real.exp (C * t) := by
  classical
  have hρ₀ : 0 < additiveOrdRadius X G := additiveOrdRadius_pos X G
  have h32 : 3 / 2 * additiveOrdRadius X G ≤ 2 * additiveOrdRadius X G := by linarith
  have h12 : additiveOrdRadius X G ≤ 2 * additiveOrdRadius X G := by linarith
  have hsub1 : Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) ⊆
      additiveGeomOrdDomain X G := by
    intro w hw
    have hw' := Metric.mem_closedBall.mp hw
    unfold additiveGeomOrdDomain
    exact Metric.mem_ball.mpr (lt_of_le_of_lt hw' (by linarith))
  have hsub2 : Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) ⊆
      additiveGeomOrdDomain X G := by
    unfold additiveGeomOrdDomain
    exact Metric.ball_subset_ball h32
  obtain ⟨Bf, hBf⟩ := (isCompact_closedBall (complexify b)
    (3 / 2 * additiveOrdRadius X G)).exists_bound_of_continuousOn (hf.continuousOn.mono hsub1)
  obtain ⟨Sc, hSc⟩ : ∃ Sc : ℝ, Sc = ∑ u : Fin m, ∑ l : Fin m, |F.coefficient u l| :=
    ⟨_, rfl⟩
  have hSc_nn : 0 ≤ Sc := by
    rw [hSc]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- Lipschitz constant of the chart backgrounds on the ball of radius `2ρ₀`.
  obtain ⟨L, hL_nn, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧
      ∀ w₀ w : ComplexSpace n, w₀ ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) →
        w ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) → ∀ l : Fin m,
          ‖(additiveChartExtension G).background w l -
            (additiveChartExtension G).background w₀ l‖ ≤ L * ‖w - w₀‖ := by
    have hLip : ∀ l : Fin m, ∃ L : ℝ, 0 ≤ L ∧
        ∀ w₀ w : ComplexSpace n, w₀ ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) →
          w ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) →
            ‖(additiveChartExtension G).background w l -
              (additiveChartExtension G).background w₀ l‖ ≤ L * ‖w - w₀‖ :=
      fun l => exists_lipschitz_on_double_ball_local hρ₀
        (((additiveChartExtension G).background_analytic l).mono
          (shiftedOrd_four_ball_subset_domain X G))
    choose Lb hLb_nn hLb using hLip
    refine ⟨∑ l, Lb l, Finset.sum_nonneg fun l _ => hLb_nn l, fun w₀ w hw₀ hw l => ?_⟩
    exact (hLb l w₀ w hw₀ hw).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ => hLb_nn i) (Finset.mem_univ l)) (norm_nonneg _))
  -- The radius: a constant depending only on the data.
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (additiveOrdRadius X G / 2)
      (1 / ((L + 1) * (4 * (1 + Sc)) ^ m)) := ⟨_, rfl⟩
  have hPpos : 0 < (L + 1) * (4 * (1 + Sc)) ^ m :=
    mul_pos (by linarith) (pow_pos (by linarith) m)
  have hρpos : 0 < ρ := by
    rw [hρdef]
    exact lt_min (half_pos hρ₀) (div_pos one_pos hPpos)
  have hρ_half : ρ ≤ additiveOrdRadius X G / 2 := by
    rw [hρdef]; exact min_le_left _ _
  have hρ_bud : ρ * ((L + 1) * (4 * (1 + Sc)) ^ m) ≤ 1 := by
    have h : ρ ≤ 1 / ((L + 1) * (4 * (1 + Sc)) ^ m) := by
      rw [hρdef]; exact min_le_right _ _
    rwa [le_div_iff₀ hPpos] at h
  refine ⟨ρ, (m : ℝ), max 1 (max Bf 0 * Real.exp (∑ l : Fin m, |ν l|)),
    ∑ l : Fin m, |ν l|, hρpos, Nat.cast_nonneg m, le_max_left _ _,
    Finset.sum_nonneg (fun l _ => abs_nonneg _), ?_⟩
  intro x₀ hx₀ t ht hsc hre
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ρ * Real.exp (-((m : ℝ) * t)) := ⟨_, rfl⟩
  rw [← hR]
  have ht_m : 0 ≤ (m : ℝ) * t := mul_nonneg (Nat.cast_nonneg m) ht
  have hR_le : R ≤ ρ := by
    rw [hR]
    exact mul_le_of_le_one_right hρpos.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht_m))
  have hR_half : R ≤ additiveOrdRadius X G / 2 := hR_le.trans hρ_half
  have hexp : Real.exp (-((m : ℝ) * t)) * Real.exp t ^ m = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; simp
  -- Points of the ball have ordinary part in the ball of radius `3ρ₀/2`.
  have hmem : ∀ y ∈ Metric.ball x₀ R,
      complexOrdinaryPart y ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) := by
    intro y hy
    have h1 : dist y x₀ < R := Metric.mem_ball.mp hy
    have h2 : dist (complexOrdinaryPart y) (complexOrdinaryPart x₀) ≤ dist y x₀ := by
      rw [dist_eq_norm, dist_eq_norm]; exact shiftedOrd_ordinary_sub_le y x₀
    have h3 : dist (complexOrdinaryPart x₀) (complexify b) < additiveOrdRadius X G :=
      Metric.mem_ball.mp hx₀
    rw [Metric.mem_ball]
    have := dist_triangle (complexOrdinaryPart y) (complexOrdinaryPart x₀) (complexify b)
    linarith
  have hU : complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (2 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball h12 hx₀
  -- The motion budget inside the ball of radius `R`.
  have hbudget : ∀ y ∈ Metric.ball x₀ R,
      (L + 1) * ‖y - x₀‖ * (4 * (1 + Sc) * Real.exp t) ^ m ≤ 1 := by
    intro y hy
    have hlt : ‖y - x₀‖ < R := by
      rw [← dist_eq_norm]; exact Metric.mem_ball.mp hy
    have hg : ‖y - x₀‖ * Real.exp t ^ m ≤ ρ := by
      calc ‖y - x₀‖ * Real.exp t ^ m ≤ R * Real.exp t ^ m :=
            mul_le_mul_of_nonneg_right hlt.le (pow_nonneg (Real.exp_nonneg t) m)
        _ = ρ * (Real.exp (-((m : ℝ) * t)) * Real.exp t ^ m) := by rw [hR]; ring
        _ = ρ := by rw [hexp, mul_one]
    calc (L + 1) * ‖y - x₀‖ * (4 * (1 + Sc) * Real.exp t) ^ m
        = ((L + 1) * (4 * (1 + Sc)) ^ m) * (‖y - x₀‖ * Real.exp t ^ m) := by
          rw [mul_pow]; ring
      _ ≤ ((L + 1) * (4 * (1 + Sc)) ^ m) * ρ :=
          mul_le_mul_of_nonneg_left hg hPpos.le
      _ = ρ * ((L + 1) * (4 * (1 + Sc)) ^ m) := mul_comm _ _
      _ ≤ 1 := hρ_bud
  -- Scales from node `j` on move by at most one in the ball of radius `R`.
  have hmot_all : ∀ y ∈ Metric.ball x₀ R, ∀ l : Fin m, j ≤ l.val →
      ‖flagScales (additiveChartExtension G) y l -
        flagScales (additiveChartExtension G) x₀ l‖ ≤ 1 := fun y hy =>
    shiftedOrd_scale_motion (additiveChartExtension G) j hL_nn ht hSc hL hU
      (Metric.ball_subset_ball h32 (hmem y hy)) hsc (hbudget y hy)
  refine ⟨fun y hy => ?_, fun x hx => ?_⟩
  · have hyD : complexOrdinaryPart y ∈ (additiveChartExtension G).domain :=
      shiftedOrd_four_ball_subset_domain X G
        (Metric.ball_subset_ball (by linarith) (hmem y hy))
    have hA1 : AnalyticAt ℂ (flagShiftFrom (additiveChartExtension G) j ν) y :=
      analyticAt_flagShiftFrom_local _ j ν hyD
    have hA2 : AnalyticAt ℂ (fun x => f (complexOrdinaryPart x)) y :=
      (hf _ (hsub2 (hmem y hy))).comp (analyticAt_complexOrdinaryPart_local y)
    exact hA1.mul hA2
  · have hshift := shiftedOrd_shift_norm_le (additiveChartExtension G) j ν ht hre
      (fun l hl => hmot_all x hx l hl)
    have hfb : ‖f (complexOrdinaryPart x)‖ ≤ max Bf 0 :=
      (hBf _ (Metric.ball_subset_closedBall (hmem x hx))).trans (le_max_left _ _)
    have hnorm : ‖flagShiftFrom (additiveChartExtension G) j ν x *
        f (complexOrdinaryPart x)‖ ≤
        Real.exp ((∑ l : Fin m, |ν l|) * (t + 1)) * max Bf 0 := by
      rw [norm_mul]
      exact mul_le_mul hshift hfb (norm_nonneg _) (Real.exp_nonneg _)
    calc ‖flagShiftFrom (additiveChartExtension G) j ν x *
          f (complexOrdinaryPart x)‖
        ≤ Real.exp ((∑ l : Fin m, |ν l|) * (t + 1)) * max Bf 0 := hnorm
      _ = Real.exp ((∑ l : Fin m, |ν l|) * t) *
            (max Bf 0 * Real.exp (∑ l : Fin m, |ν l|)) := by
          rw [show (∑ l : Fin m, |ν l|) * (t + 1) =
            (∑ l : Fin m, |ν l|) * t + ∑ l : Fin m, |ν l| by ring, Real.exp_add]
          ring
      _ ≤ Real.exp ((∑ l : Fin m, |ν l|) * t) *
            max 1 (max Bf 0 * Real.exp (∑ l : Fin m, |ν l|)) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_nonneg _)
      _ = max 1 (max Bf 0 * Real.exp (∑ l : Fin m, |ν l|)) *
            Real.exp ((∑ l : Fin m, |ν l|) * t) := mul_comm _ _

end Hilbert16.AdditiveA
