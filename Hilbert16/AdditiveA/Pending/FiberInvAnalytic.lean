import Hilbert16.AdditiveA.FormalTransform
import Hilbert16.AdditiveA.Pending.ParamTaylor
import Hilbert16.AdditiveA.Pending.TsumAnalytic
/-! # The inverse of `u ∂_u - 1` preserves joint analyticity -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric

/- Proof sketch. Analyticity is local. Around `(x₀, u₀) ∈ U ×ˢ ball 0 ρ`, choose
`‖u₀‖ < ρ₁ < ρ₂ < ρ` and a closed ball `closedBall x₀ δ ⊆ U`. Continuity bounds `F` on
the compact product with `closedBall 0 ρ₂`. `param_taylor` gives analytic coefficients
`c_m x = iteratedDeriv m (F x) 0 / m!` with `‖c_m x‖ ≤ M / ρ₂ ^ m`. The coefficients
`t_m x = c_(m+2) x / (m+1)` are bounded by `M / ρ₂ ^ (m+2)`, whose products with `ρ₁ ^ m`
are summable by a geometric bound. Thus `analyticOnNhd_tsum_pow` gives an analytic series on
the smaller product. The identity
`fiberInv (F x) u = -F x 0 + u ^ 2 * ∑' m, t_m x * u ^ m` completes the argument. -/
/-- The normalized inverse of `u ∂_u - 1`, applied in `u` to a jointly
analytic function, is jointly analytic on the same product. -/
theorem fiberInv_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {ρ : ℝ} {F : E → ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ (fun p : E × ℂ => F p.1 p.2) (U ×ˢ ball 0 ρ)) :
    AnalyticOnNhd ℂ (fun p : E × ℂ => fiberInv (F p.1) p.2) (U ×ˢ ball 0 ρ) := by
  classical
  by_cases hρ : 0 < ρ
  · intro p hp
    rcases p with ⟨x₀, u₀⟩
    rcases hp with ⟨hx₀, hu₀⟩
    have hu₀norm : ‖u₀‖ < ρ := by
      simpa [Metric.mem_ball, dist_zero_right] using hu₀
    let r₁ : ℝ := (‖u₀‖ + ρ) / 2
    let r₂ : ℝ := (r₁ + ρ) / 2
    have hu₀r₁ : ‖u₀‖ < r₁ := by dsimp [r₁]; linarith
    have hr₁r₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
    have hr₂ρ : r₂ < ρ := by dsimp [r₁, r₂]; linarith
    have hr₁pos : 0 < r₁ := by dsimp [r₁]; linarith [norm_nonneg u₀, hρ]
    have hr₂pos : 0 < r₂ := by dsimp [r₁, r₂]; linarith [norm_nonneg u₀, hρ]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    let δ : ℝ := ε / 2
    have hδpos : 0 < δ := by dsimp [δ]; linarith
    have hδε : δ < ε := by dsimp [δ]; linarith
    have hclosed : closedBall x₀ δ ⊆ U :=
      (Metric.closedBall_subset_ball hδε).trans hball
    letI : ProperSpace E := FiniteDimensional.proper ℂ E
    let P : Set (E × ℂ) := ball x₀ δ ×ˢ ball 0 r₂
    let P₁ : Set (E × ℂ) := ball x₀ δ ×ˢ ball 0 r₁
    let K : Set (E × ℂ) := closedBall x₀ δ ×ˢ closedBall 0 r₂
    have hPsub : P ⊆ U ×ˢ ball 0 ρ := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact ⟨hclosed (Metric.ball_subset_closedBall hx),
        (Metric.ball_subset_ball hr₂ρ.le) hy⟩
    have hFlocal : AnalyticOnNhd ℂ (fun q : E × ℂ => F q.1 q.2) P := hF.mono hPsub
    have hKcompact : IsCompact K := by
      dsimp [K]
      exact (isCompact_closedBall x₀ δ).prod (isCompact_closedBall 0 r₂)
    have hKsub : K ⊆ U ×ˢ ball 0 ρ := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hyNorm : ‖y‖ ≤ r₂ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy
      exact ⟨hclosed hx, by
        simpa [Metric.mem_ball, dist_zero_right] using hyNorm.trans_lt hr₂ρ⟩
    have hKne : K.Nonempty := by
      refine ⟨(x₀, 0), ?_⟩
      exact ⟨Metric.mem_closedBall_self hδpos.le, Metric.mem_closedBall_self hr₂pos.le⟩
    have hcont : ContinuousOn (fun q : E × ℂ => F q.1 q.2) (U ×ˢ ball 0 ρ) :=
      hF.differentiableOn.continuousOn
    have hnorm : ContinuousOn (fun q : E × ℂ => ‖F q.1 q.2‖) K :=
      (hcont.mono hKsub).norm
    obtain ⟨q₀, hq₀, hmax⟩ := hKcompact.exists_isMaxOn hKne hnorm
    let M : ℝ := ‖F q₀.1 q₀.2‖
    have hMnonneg : 0 ≤ M := by positivity
    have hmax' : ∀ q ∈ K, ‖F q.1 q.2‖ ≤ M := by
      intro q hq
      simpa [M] using (isMaxOn_iff.mp hmax) q hq
    have hbound : ∀ x ∈ ball x₀ δ, ∀ y ∈ ball (0 : ℂ) r₂, ‖F x y‖ ≤ M := by
      intro x hx y hy
      have hxy : (x, y) ∈ K :=
        ⟨Metric.ball_subset_closedBall hx, Metric.ball_subset_closedBall hy⟩
      exact hmax' (x, y) hxy
    obtain ⟨hca, hcb, _⟩ := param_taylor (E := E) isOpen_ball hr₂pos
      (f := F) hFlocal hbound
    let t : ℕ → E → ℂ := fun m x =>
      (iteratedDeriv (m + 2) (F x) 0 / ((m + 2).factorial : ℂ)) /
        ((m + 1 : ℕ) : ℂ)
    have ht : ∀ m, AnalyticOnNhd ℂ (t m) (ball x₀ δ) := by
      intro m
      simpa [t] using (hca (m + 2)).div_const (c := ((m + 1 : ℕ) : ℂ))
    let B : ℕ → ℝ := fun m => M / r₂ ^ (m + 2)
    have htbound : ∀ m, ∀ x ∈ ball x₀ δ, ‖t m x‖ ≤ B m := by
      intro m x hx
      have hcoef := hcb x hx (m + 2)
      have hdenNorm : (1 : ℝ) ≤ ‖((m + 1 : ℕ) : ℂ)‖ := by
        rw [Complex.norm_natCast]
        exact_mod_cast (show 1 ≤ m + 1 by omega)
      have hcoef' :
          ‖iteratedDeriv (m + 2) (F x) 0 / ((m + 2).factorial : ℂ)‖ ≤
            M / r₂ ^ (m + 2) := by simpa using hcoef
      calc
        ‖t m x‖ =
            ‖iteratedDeriv (m + 2) (F x) 0 / ((m + 2).factorial : ℂ)‖ /
              ‖((m + 1 : ℕ) : ℂ)‖ := by
            dsimp [t]
            rw [norm_div]
        _ ≤ ‖iteratedDeriv (m + 2) (F x) 0 / ((m + 2).factorial : ℂ)‖ :=
          div_le_self (norm_nonneg _) hdenNorm
        _ ≤ M / r₂ ^ (m + 2) := hcoef'
    let q : ℝ := r₁ / r₂
    let C : ℝ := M / r₂ ^ 2
    have hq0 : 0 ≤ q := by dsimp [q]; positivity
    have hq1 : q < 1 := by
      dsimp [q]
      exact (div_lt_one hr₂pos).2 hr₁r₂
    have hgeom : Summable (fun m : ℕ => q ^ m) :=
      summable_geometric_of_lt_one hq0 hq1
    have hratio : ∀ a b D : ℝ, b ≠ 0 → ∀ m : ℕ,
        D / b ^ (m + 2) * a ^ m = (D / b ^ 2) * (a / b) ^ m := by
      intro a b D hb m
      rw [pow_add, div_pow]
      field_simp [hb]
    have hBgeom : ∀ m, B m * r₁ ^ m = C * q ^ m := by
      intro m
      change M / r₂ ^ (m + 2) * r₁ ^ m = (M / r₂ ^ 2) * (r₁ / r₂) ^ m
      exact hratio r₁ r₂ M hr₂pos.ne' m
    have hsum : Summable (fun m : ℕ => B m * r₁ ^ m) := by
      have heq : (fun m : ℕ => B m * r₁ ^ m) = fun m => C * q ^ m := by
        funext m
        exact hBgeom m
      rw [heq]
      exact hgeom.mul_left C
    have hseries : AnalyticOnNhd ℂ
        (fun q : E × ℂ => ∑' m, t m q.1 * q.2 ^ m) P₁ :=
      analyticOnNhd_tsum_pow (E := E) isOpen_ball hr₁pos ht htbound hsum
    have htsum (x : E) (u : ℂ) (hx : x ∈ ball x₀ δ) (hu : u ∈ ball (0 : ℂ) r₁) :
        Summable (fun m => t m x * u ^ m) := by
      have huNorm : ‖u‖ ≤ r₁ := by
        have hu' : dist u 0 < r₁ := Metric.mem_ball.mp hu
        simpa [dist_zero_right] using hu'.le
      apply Summable.of_norm_bounded hsum
      intro m
      have htM : 0 ≤ B m := by dsimp [B]; positivity
      calc
        ‖t m x * u ^ m‖ = ‖t m x‖ * ‖u‖ ^ m := by simp [norm_pow]
        _ ≤ B m * r₁ ^ m :=
          mul_le_mul (htbound m x hx) (pow_le_pow_left₀ (norm_nonneg _) huNorm m)
            (pow_nonneg (norm_nonneg _) _) htM
    have hzero : AnalyticOnNhd ℂ (fun q : E × ℂ => F q.1 0) P₁ := by
      exact AnalyticOnNhd.comp₂ hFlocal analyticOnNhd_fst analyticOnNhd_const
        (fun q hq => ⟨hq.1, Metric.mem_ball_self hr₂pos⟩)
    have hpower : AnalyticOnNhd ℂ (fun q : E × ℂ => q.2 ^ 2) P₁ :=
      analyticOnNhd_snd.pow 2
    have hlocal : AnalyticOnNhd ℂ
        (fun q : E × ℂ => -F q.1 0 + q.2 ^ 2 * ∑' m, t m q.1 * q.2 ^ m) P₁ :=
      hzero.neg.add (hpower.mul hseries)
    have hP₁open : IsOpen P₁ := isOpen_ball.prod isOpen_ball
    have htarget : AnalyticOnNhd ℂ
        (fun q : E × ℂ => fiberInv (F q.1) q.2) P₁ := by
      apply hlocal.congr hP₁open
      intro q hq
      symm
      change fiberInv (F q.1) q.2 =
        -F q.1 0 + q.2 ^ 2 * ∑' m, t m q.1 * q.2 ^ m
      unfold fiberInv
      congr 1
      rw [← (htsum q.1 q.2 hq.1 hq.2).tsum_mul_left (q.2 ^ 2)]
      apply tsum_congr
      intro m
      dsimp [t]
      rw [pow_add]
      ring
    exact htarget (x₀, u₀) ⟨Metric.mem_ball_self hδpos, by
      simpa [Metric.mem_ball, dist_zero_right] using hu₀r₁⟩
  · intro p hp
    rcases p with ⟨x, u⟩
    rcases hp with ⟨_, hu⟩
    have hu' : ‖u‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hu
    exfalso
    exact (not_lt_of_ge (le_trans (le_of_not_gt hρ) (norm_nonneg u))) hu'

end Hilbert16.AdditiveA
