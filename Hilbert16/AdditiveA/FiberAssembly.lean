import Mathlib.Analysis.Calculus.SmoothSeries
import Hilbert16.AdditiveA.FiberCoefficients
import Hilbert16.AdditiveA.FiberParts
import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveA.Pending.CompositionCoeff
import Hilbert16.AdditiveA.Pending.FiberMajorantSum
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveA.Pending.LateralFieldAnalytic
import Hilbert16.AdditiveA.Pending.ParamTaylor
import Hilbert16.AdditiveA.Pending.PolyCoeffFacts
import Hilbert16.AdditiveA.Pending.PowerSeriesFacts
import Hilbert16.AdditiveA.Pending.TsumAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAEquation
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The convergent fiber change on one lateral polygon

The fiber change is the power series `T (x, u) = Σ_m t_m (x) u ^ m` of the recursively
defined coefficients. The majorant sequence has bounded partial sums at a quarter of the
field's state radius, which gives convergence, analyticity, the majorant bounds and the
regularity on an eighth of the state radius. The linearized equation holds because both sides
have the same power series in `u`: termwise differentiation on the left, and on the right the
expansion of the quadratic remainder composed with the fiber series.
Source: `06-additive.tex:236–245,356–364`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Polynomial
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The majorant of the fiber coefficients, depending only on the field's state radius. -/
def lateralFiberMajorant (r : ℝ) (m : ℕ) : ℝ :=
  (15 / 14) ^ (m - 1) * fiberMajorant 15 (r / 1200) (15 / 14 * (20 / (9 * r))) m

/-- The fiber change on one polygon, with all fields of the lateral fiber record. -/
structure FiberSlice (S : AdditiveASpec) (G : AdditiveLateralGeometry) (ρ η : ℝ)
    (upper : Bool) (q R : ℝ) (graph : AdditiveLateralPoint S → ℂ) where
  transform : AdditiveLateralPoint S → ℂ → ℂ
  coefficient : AdditiveLateralPoint S → ℕ → ℂ
  transform_analytic : AnalyticOnNhd ℂ (fun y : AdditiveLateralPoint S × ℂ => transform y.1 y.2)
    {y | y.1 ∈ additiveAParameterDomain G S ρ η upper q R ∧ ‖y.2‖ < S.stateRadius / 8}
  coefficient_analytic : ∀ m, AnalyticOnNhd ℂ (fun x => coefficient x m)
    (additiveAParameterDomain G S ρ η upper q R)
  zero_coefficient : ∀ x, coefficient x 0 = graph x
  linear_coefficient : ∀ x, coefficient x 1 = 1
  taylor_coefficient : ∀ x m, x ∈ additiveAParameterDomain G S ρ η upper q R →
    coefficient x m = ((deriv : (ℂ → ℂ) → ℂ → ℂ)^[m]) (transform x) 0 / (m.factorial : ℂ)
  converges : ∀ x u, x ∈ additiveAParameterDomain G S ρ η upper q R →
    ‖u‖ < S.stateRadius / 8 → HasSum (fun m => coefficient x m * u ^ m) (transform x u)
  majorizes : ∀ x m, x ∈ additiveAParameterDomain G S ρ η upper q R → 2 ≤ m →
    ‖coefficient x m‖ ≤ lateralFiberMajorant S.stateRadius m
  regular : ∀ x u, x ∈ additiveAParameterDomain G S ρ η upper q R →
    ‖u‖ < S.stateRadius / 8 → ‖deriv (transform x) u - 1‖ ≤ 1 / 4
  fiber_boundary : ∀ z a m, z ∈ G.innerRoom upper q R →
    a ∈ radialProfileBox S.slow (complexify S.parameterCenter) ρ η R → 2 ≤ m →
    coefficient (z, (if S.sign = -1 then G.factor * R else -(G.factor * R) : ℝ), a) m = 0
  linearization : ∀ x u, x ∈ additiveAParameterDomain G S ρ η upper q R →
    ‖u‖ < S.stateRadius / 8 →
    deriv (fun w => transform (x.1, w, x.2.2) u) x.2.1 +
      additiveALinearSlope G S upper q R x (graph x) * u * deriv (transform x) u =
      additiveAEquation G S upper q R x (transform x u)

/-- Facts about the majorant at the radius `r / 4`: nonnegativity, the values at `0` and `1`,
summability, and the bound `r / 32` of the tail from order two. -/
theorem lateralFiberMajorant_facts {r : ℝ} (hr : 0 < r) :
    (∀ m, 0 ≤ fiberMajorant 15 (r / 1200) (15 / 14 * (20 / (9 * r))) m) ∧
      fiberMajorant 15 (r / 1200) (15 / 14 * (20 / (9 * r))) 1 = 1 ∧
      Summable (fun m => fiberMajorant 15 (r / 1200) (15 / 14 * (20 / (9 * r))) (m + 2) *
        (r / 4) ^ (m + 2)) ∧
      ∑' m, fiberMajorant 15 (r / 1200) (15 / 14 * (20 / (9 * r))) (m + 2) * (r / 4) ^ (m + 2) ≤
        r / 32 := by
  set μ := fiberMajorant 15 (r / 1200) (15 / 14 * (20 / (9 * r))) with hμ
  have hθ : (15 / 14 * (20 / (9 * r))) * (r / 4 + r / 32) ≤ 4 / 5 := by
    field_simp; norm_num
  have hy : r / 4 + 5 * 15 * (r / 1200) * ((15 / 14 * (20 / (9 * r))) * (r / 4 + r / 32)) ^ 2 ≤
      r / 4 + r / 32 := by
    have h1 : (15 / 14 * (20 / (9 * r))) * (r / 4 + r / 32) = 75 / 112 := by
      field_simp; norm_num
    rw [h1]; nlinarith
  obtain ⟨hnn, h0, h1, -, hsum⟩ := fiberMajorant_facts (K := 15) (C := r / 1200)
    (θ := 15 / 14 * (20 / (9 * r))) (r := r / 4) (y := r / 4 + r / 32) (by norm_num)
    (by positivity) (by positivity) (by positivity) (by linarith) hθ hy
  have htail : ∀ n, ∑ i ∈ Finset.range n, μ (i + 2) * (r / 4) ^ (i + 2) ≤ r / 32 := by
    intro n
    have h := hsum (n + 2)
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h
    rw [h0, h1] at h
    simp only [zero_add, pow_zero, mul_one, pow_one, one_mul, zero_mul, add_zero] at h
    have : ∑ i ∈ Finset.range n, μ (i + 2) * (r / 4) ^ (i + 2) =
        ∑ i ∈ Finset.range n, μ (i + 1 + 1) * (r / 4) ^ (i + 1 + 1) := rfl
    rw [this, hμ]
    linarith
  have hnn' : ∀ n, 0 ≤ μ (n + 2) * (r / 4) ^ (n + 2) := fun n => by
    have := hnn (n + 2); positivity
  exact ⟨hnn, h1, summable_of_sum_range_le hnn' htail, Real.tsum_le_of_sum_range_le hnn' htail⟩

theorem natCast_le_pow_28_15 (m : ℕ) : (m : ℝ) ≤ (28 / 15) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m <;> norm_num
    · have hm : (2 : ℝ) ≤ m := by exact_mod_cast h
      push_cast
      nlinarith

theorem natCast_mul_pow_le_one (m : ℕ) : (m : ℝ) * (15 / 28) ^ m ≤ 1 := by
  have h := natCast_le_pow_28_15 m
  have hpos : (0 : ℝ) < (15 / 28) ^ m := by positivity
  calc (m : ℝ) * (15 / 28) ^ m ≤ (28 / 15) ^ m * (15 / 28) ^ m :=
        mul_le_mul_of_nonneg_right h hpos.le
    _ = 1 := by rw [← mul_pow]; norm_num

set_option maxHeartbeats 1000000 in
/-- The power series of recursively defined fiber coefficients satisfies the linearized
equation, once the coefficients, their forcings and the coefficients weighted by their order
are bounded by a summable sequence whose sum is below the Taylor radius of the remainder.
Source: `06-additive.tex:236–245,356–364`. -/
theorem fiber_series_linearization (S : AdditiveASpec) (G : AdditiveLateralGeometry)
    (hG : StandardGeometry G) (ρ η : ℝ) (upper : Bool) (q R : ℝ) (hq : G.threshold < q)
    (hR : 4 * q < R) (hfield : LateralFieldRoom S G ρ η) {graph : AdditiveLateralPoint S → ℂ}
    (hg : AnalyticOnNhd ℂ graph (additiveAParameterDomain G S ρ η upper q R))
    (hgs : ∀ x ∈ additiveAParameterDomain G S ρ η upper q R, ‖graph x‖ ≤ S.stateRadius / 128)
    (hgeq : ∀ x ∈ additiveAParameterDomain G S ρ η upper q R,
      HasDerivAt (fun w => graph (x.1, w, x.2.2)) (additiveAEquation G S upper q R x (graph x))
        x.2.1)
    {E₀ : ℝ} (hE : ∀ x ∈ additiveAParameterDomain G S ρ η upper q R,
      ‖additiveAEquation G S upper q R x (graph x)‖ ≤ E₀)
    (hslope : ∀ x ∈ additiveAParameterDomain G S ρ η upper q R,
      ‖additiveALinearSlope G S upper q R x (graph x) - S.sign‖ ≤ 1 / 64)
    (hrem : ∀ x ∈ additiveAParameterDomain G S ρ η upper q R,
      ∀ y ∈ Metric.ball (0 : ℂ) (9 * S.stateRadius / 20),
        ‖fiberRemainder S G upper q R graph x y‖ ≤ S.stateRadius / 1200)
    (hgdiff : ∀ x ∈ additiveAParameterDomain G S ρ η upper q R,
      HasDerivAt (fun v => additiveAFieldValue G S upper q R x v)
        (additiveAStateSlope G S upper q R x (graph x)) (graph x))
    {t : ℕ → AdditiveLateralPoint S → ℂ} (ht0 : ∀ x, t 0 x = graph x) (ht1 : ∀ x, t 1 x = 1)
    (hode : ∀ m, 2 ≤ m → ∀ x ∈ additiveAParameterDomain G S ρ η upper q R,
      HasDerivAt (fun w => t m (x.1, w, x.2.2))
        (fiberForcing (fiberTaylor S G upper q R graph) t m x -
          ((m - 1 : ℕ) : ℂ) * additiveALinearSlope G S upper q R x (graph x) * t m x) x.2.1)
    {B : ℕ → ℝ} (hB0 : B 0 = 0)
    (hB : ∀ m : ℕ, 1 ≤ m → ∀ y ∈ additiveAParameterDomain G S ρ η upper q R,
      (m : ℝ) * (‖t m y‖ * (S.stateRadius / 8) ^ m) ≤ B m)
    (hBF : ∀ m : ℕ, 2 ≤ m → ∀ y ∈ additiveAParameterDomain G S ρ η upper q R,
      ‖fiberForcing (fiberTaylor S G upper q R graph) t m y‖ * (S.stateRadius / 8) ^ m ≤ B m)
    (hBsum : Summable B) (hBtot : ∑' m, B m < 9 * S.stateRadius / 20)
    (x : AdditiveLateralPoint S) (u : ℂ) (hx : x ∈ additiveAParameterDomain G S ρ η upper q R)
    (hu : ‖u‖ < S.stateRadius / 8) :
    deriv (fun w => ∑' m, t m (x.1, w, x.2.2) * u ^ m) x.2.1 +
      additiveALinearSlope G S upper q R x (graph x) * u * deriv (fun v => ∑' m, t m x * v ^ m) u =
      additiveAEquation G S upper q R x (∑' m, t m x * u ^ m) := by
  classical
  set U := additiveAParameterDomain G S ρ η upper q R with hUdef
  set s : ℝ := S.stateRadius / 8 with hs
  have hrS := S.stateRadius_positive
  have hs0 : 0 < s := by positivity
  obtain ⟨hZopen, hΩopen, hAopen, -, -⟩ := lateral_field_analytic S G ρ η upper q R hq hR hfield
  have hUopen : IsOpen U := hZopen.prod (hΩopen.prod hAopen)
  have hBnn : ∀ m, 0 ≤ B m := by
    intro m
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, hB0]
    · have := hB m h x hx
      have : 0 ≤ (m : ℝ) * (‖t m x‖ * s ^ m) := by positivity
      linarith
  have htB : ∀ m, 1 ≤ m → ∀ y ∈ U, ‖t m y‖ * s ^ m ≤ B m := by
    intro m hm y hy
    have h1 := hB m hm y hy
    have h2 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : 0 ≤ ‖t m y‖ * s ^ m := by positivity
    nlinarith
  have hsumx : ∀ y ∈ U, Summable (fun m => ‖t m y‖ * s ^ m) := by
    intro y hy
    refine (summable_nat_add_iff 1).mp ?_
    exact Summable.of_nonneg_of_le (fun m => by positivity) (fun m => htB (m + 1) (by omega) y hy)
      ((summable_nat_add_iff 1).mpr hBsum)
  have hpsf := fun y (hy : y ∈ U) => power_series_facts hs0 (hsumx y hy)
  set T : AdditiveLateralPoint S → ℂ → ℂ := fun y v => ∑' m, t m y * v ^ m with hTdef
  show deriv (fun w => T (x.1, w, x.2.2) u) x.2.1 +
      additiveALinearSlope G S upper q R x (graph x) * u * deriv (T x) u =
      additiveAEquation G S upper q R x (T x u)
  set c := fiberTaylor S G upper q R graph with hcdef
  set 𝔞 : AdditiveLateralPoint S → ℂ := fun y => additiveALinearSlope G S upper q R y (graph y)
    with h𝔞def
  have hσn : ‖(S.sign : ℂ)‖ = 1 := by rcases S.sign_choice with h | h <;> simp [h]
  have h𝔞b : ∀ y ∈ U, ‖𝔞 y‖ ≤ 65 / 64 := by
    intro y hy
    have h1 := hslope y hy
    calc ‖𝔞 y‖ = ‖(𝔞 y - S.sign) + S.sign‖ := by ring_nf
      _ ≤ ‖𝔞 y - S.sign‖ + ‖(S.sign : ℂ)‖ := norm_add_le _ _
      _ ≤ 65 / 64 := by rw [hσn]; linarith
  -- (1) the lateral derivative, termwise
  let td : ℕ → AdditiveLateralPoint S → ℂ := fun n y =>
    if n = 0 then additiveAEquation G S upper q R y (graph y) else if n = 1 then 0 else
      fiberForcing c t n y - ((n - 1 : ℕ) : ℂ) * 𝔞 y * t n y
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.mp hΩopen x.2.1 hx.2.1
  have hpt : ∀ w ∈ Metric.ball x.2.1 ε₀, ((x.1, w, x.2.2) : AdditiveLateralPoint S) ∈ U :=
    fun w hw => ⟨hx.1, hball hw, hx.2.2⟩
  set D : ℕ → ℝ := fun n => if n = 0 then E₀ * s ^ 0 else 3 * B n with hD
  have hDsum : Summable D := by
    refine (summable_nat_add_iff 1).mp ?_
    have := ((summable_nat_add_iff 1).mpr hBsum).mul_left 3
    refine this.congr (fun n => ?_)
    simp only [hD, if_neg (show n + 1 ≠ 0 by omega)]
  have htdb : ∀ n, ∀ w ∈ Metric.ball x.2.1 ε₀, ‖td n (x.1, w, x.2.2) * u ^ n‖ ≤ D n := by
    intro n w hw
    have hy := hpt w hw
    rw [norm_mul, norm_pow]
    have hus : ‖u‖ ^ n ≤ s ^ n := pow_le_pow_left₀ (norm_nonneg _) hu.le _
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · simp only [td, if_true, hD]
        exact mul_le_mul (hE _ hy) hus (by positivity) ((norm_nonneg _).trans (hE _ hy))
      · simp only [td, if_neg (show (1 : ℕ) ≠ 0 by omega), if_true, norm_zero, zero_mul, hD]
        have := hBnn 1; positivity
    · simp only [td, if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega), hD]
      have hF := hBF n hn _ hy
      have htn := hB n (by omega) _ hy
      have hn1 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      have h𝔞 := h𝔞b _ hy
      have hsn : 0 ≤ s ^ n := by positivity
      have hstep : ‖fiberForcing c t n (x.1, w, x.2.2) -
          ((n - 1 : ℕ) : ℂ) * 𝔞 (x.1, w, x.2.2) * t n (x.1, w, x.2.2)‖ * s ^ n ≤ 3 * B n := by
        have h1 : ‖fiberForcing c t n (x.1, w, x.2.2) -
            ((n - 1 : ℕ) : ℂ) * 𝔞 (x.1, w, x.2.2) * t n (x.1, w, x.2.2)‖ ≤
            ‖fiberForcing c t n (x.1, w, x.2.2)‖ +
              (n : ℝ) * (65 / 64) * ‖t n (x.1, w, x.2.2)‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          gcongr
        have h2 : (n : ℝ) * (65 / 64) * ‖t n (x.1, w, x.2.2)‖ * s ^ n ≤ 2 * B n := by
          have : (n : ℝ) * (65 / 64) * ‖t n (x.1, w, x.2.2)‖ * s ^ n =
              (65 / 64) * ((n : ℝ) * (‖t n (x.1, w, x.2.2)‖ * s ^ n)) := by ring
          rw [this]
          have := hBnn n
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h1 hsn]
      calc _ ≤ ‖fiberForcing c t n (x.1, w, x.2.2) -
            ((n - 1 : ℕ) : ℂ) * 𝔞 (x.1, w, x.2.2) * t n (x.1, w, x.2.2)‖ * s ^ n :=
            mul_le_mul_of_nonneg_left hus (norm_nonneg _)
        _ ≤ 3 * B n := hstep
  have hderiv_n : ∀ n, ∀ w ∈ Metric.ball x.2.1 ε₀,
      HasDerivAt (fun w' => t n (x.1, w', x.2.2) * u ^ n) (td n (x.1, w, x.2.2) * u ^ n) w := by
    intro n w hw
    have hy := hpt w hw
    refine HasDerivAt.mul_const ?_ _
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · simp only [td, if_true, ht0]
        exact hgeq _ hy
      · simp only [td, if_neg (show (1 : ℕ) ≠ 0 by omega), if_true, ht1]
        exact hasDerivAt_const _ _
    · simp only [td, if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega)]
      exact hode n hn _ hy
  have hsum0 : Summable (fun n => t n x * u ^ n) :=
    ((hpsf x hx).1 u (mem_ball_zero_iff.mpr hu)).summable
  have hW := hasDerivAt_tsum_of_isPreconnected hDsum Metric.isOpen_ball
    (convex_ball x.2.1 ε₀).isPreconnected hderiv_n htdb (Metric.mem_ball_self hε₀) hsum0
    (Metric.mem_ball_self hε₀)
  have hWsum : HasSum (fun n => td n x * u ^ n) (∑' n, td n x * u ^ n) :=
    (Summable.of_norm_bounded hDsum (fun n => htdb n x.2.1 (Metric.mem_ball_self hε₀))).hasSum
  -- (2) the state derivative, termwise
  obtain ⟨hU', hUs⟩ := (hpsf x hx).2.2 u (mem_ball_zero_iff.mpr hu)
  have hEuler : HasSum (fun n => 𝔞 x * n * t n x * u ^ n)
      (𝔞 x * u * ∑' m, ((m + 1 : ℕ) : ℂ) * t (m + 1) x * u ^ m) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
    convert hUs.mul_left (𝔞 x * u) using 1
    funext m
    push_cast
    ring
  -- (3) the right side
  set Dv := T x u - graph x with hDv
  have hTgraph : graph x + Dv = T x u := by rw [hDv]; ring
  have hRHS : additiveAEquation G S upper q R x (T x u) =
      additiveAEquation G S upper q R x (graph x) + 𝔞 x * Dv +
        fiberRemainder S G upper q R graph x Dv := by
    simp only [fiberRemainder, hTgraph, 𝔞, additiveAEquation, additiveALinearSlope, hDv]
    ring
  -- (4) the deviation as a series
  let d : ℕ → ℂ := fun n => if n = 0 then 0 else t n x
  have hd : HasSum (fun n => d n * u ^ n) Dv := by
    have h := ((hpsf x hx).1 u (mem_ball_zero_iff.mpr hu)).update 0 0
    convert h using 1
    · funext n
      by_cases hn : n = 0
      · subst hn; simp [d]
      · simp [d, hn, Function.update_of_ne hn]
    · simp only [hDv, ht0, pow_zero, mul_one]; ring
  -- (5) the remainder as a composition
  have hdbound : ∀ j, ‖d j‖ * s ^ j ≤ B j := by
    intro j
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp [d, hB0]
    · simp only [d, if_neg (show j ≠ 0 by omega)]
      exact htB j h x hx
  have hdsum : Summable (fun j => ‖d j‖ * s ^ j) :=
    Summable.of_nonneg_of_le (fun j => by positivity) hdbound hBsum
  have hdsmall : ∑' j, ‖d j‖ * s ^ j < 9 * S.stateRadius / 20 :=
    (hdsum.tsum_le_tsum hdbound hBsum).trans_lt hBtot
  have hDvnorm : ‖Dv‖ < 9 * S.stateRadius / 20 := by
    rw [← hd.tsum_eq]
    refine (lt_of_le_of_lt ?_ hdsmall)
    refine tsum_of_norm_bounded hdsum.hasSum (fun j => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu.le _) (norm_nonneg _)
  obtain ⟨-, hcb, hcsum⟩ := param_taylor (E := AdditiveLateralPoint S) hUopen
    (by positivity : (0 : ℝ) < 9 * S.stateRadius / 20)
    (f := fiberRemainder S G upper q R graph)
    ((fiber_remainder_analytic S G hG ρ η upper q R hq hR hfield hg hgs).2.mono
      (prod_mono subset_rfl (Metric.ball_subset_ball (by linarith)))) hrem
  have hRsum := (hcsum x hx Dv (mem_ball_zero_iff.mpr hDvnorm)).tsum_eq
  have hcomp := hasSum_comp_coeff (d := d) (c := fun k => c k x) hs0 (by simp [d]) hdsum
    hdsmall (hcb x hx) u hu
  rw [hd.tsum_eq] at hcomp
  have hRser : HasSum (fun m => (∑ k ∈ Finset.range (m + 1), c k x *
      ((∑ j ∈ Finset.range (m + 1), Polynomial.C (d j) * Polynomial.X ^ j) ^ k).coeff m) *
        u ^ m) (fiberRemainder S G upper q R graph x Dv) := by
    rw [← hRsum]; exact hcomp
  -- (6) the coefficients of the composition
  have hc0 : c 0 x = 0 := by
    simp [hcdef, fiberTaylor, fiberRemainder]
  have hc1 : c 1 x = 0 := by
    have hdiff : HasDerivAt (fiberRemainder S G upper q R graph x) 0 0 := by
      have h1 : HasDerivAt (fun y => additiveAFieldValue G S upper q R x (graph x + y))
          (additiveAStateSlope G S upper q R x (graph x)) 0 := by
        exact HasDerivAt.comp_const_add (graph x) 0 (by simpa using hgdiff x hx)
      have h2 := ((h1.sub_const (additiveAFieldValue G S upper q R x (graph x))).sub
        ((hasDerivAt_id (0 : ℂ)).const_mul (additiveAStateSlope G S upper q R x (graph x)))).div_const
        x.2.1
      convert h2 using 1
      · rfl
      · simp
    simp only [hcdef, fiberTaylor, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
    exact hdiff.deriv
  have hG : ∀ m, 2 ≤ m → (∑ k ∈ Finset.range (m + 1), c k x *
      ((∑ j ∈ Finset.range (m + 1), Polynomial.C (d j) * Polynomial.X ^ j) ^ k).coeff m) =
      fiberForcing c t m x := by
    intro m hm
    have hpoly : (∑ j ∈ Finset.range (m + 1), Polynomial.C (d j) * Polynomial.X ^ j) =
        fiberPoly t m x + Polynomial.C (t m x) * Polynomial.X ^ m := by
      ext i
      rw [Polynomial.finset_sum_coeff, Polynomial.coeff_add, fiberPoly_coeff,
        Polynomial.coeff_C_mul_X_pow]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      by_cases h0 : i = 0
      · subst h0; simp [d, show m ≠ 0 by omega, show (0 : ℕ) ≠ m by omega]
      by_cases h1 : i = 1
      · subst h1; simp [d, ht1, show (1 : ℕ) ≠ m by omega, show m ≠ 1 by omega, show m ≠ 0 by omega]
      by_cases hi : i < m
      · have him : i ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
        have hii : i ∈ Finset.Ico 2 m := Finset.mem_Ico.mpr ⟨by omega, hi⟩
        simp [d, him, hii, h0, h1, show i ≠ m by omega]
      by_cases hm' : i = m
      · subst hm'
        simp [d, h0, h1]
      · have him : i ∉ Finset.range (m + 1) := by simp; omega
        have hii : i ∉ Finset.Ico 2 m := by simp; omega
        simp [him, hii, h1, hm']
    have hP0 : (fiberPoly t m x).coeff 0 = 0 := by simp [fiberPoly_coeff]
    rw [hpoly]
    unfold fiberForcing
    rw [← Finset.sum_subset (s₁ := Finset.Icc 2 m) (s₂ := Finset.range (m + 1))
      (fun k hk => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
      (fun k hk2 hk => by
        have h3 := Finset.mem_range.mp hk2
        have : k = 0 ∨ k = 1 := by simp at hk; omega
        rcases this with rfl | rfl
        · rw [hc0, zero_mul]
        · rw [hc1, zero_mul])]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [(poly_coeff_facts (K := ℂ)).1 _ _ m k hP0 (by omega) (Finset.mem_Icc.mp hk).1]
  -- (7) compare the two series
  have hL : HasSum (fun n => td n x * u ^ n + 𝔞 x * n * t n x * u ^ n)
      (deriv (fun w => T (x.1, w, x.2.2) u) x.2.1 + 𝔞 x * u * deriv (T x) u) := by
    rw [hW.deriv, hU'.deriv]
    exact hWsum.add hEuler
  have hR : HasSum (fun n => ((if n = 0 then additiveAEquation G S upper q R x (graph x) else 0) +
      𝔞 x * (d n * u ^ n)) + (∑ k ∈ Finset.range (n + 1), c k x *
        ((∑ j ∈ Finset.range (n + 1), Polynomial.C (d j) * Polynomial.X ^ j) ^ k).coeff n) *
          u ^ n)
      (additiveAEquation G S upper q R x (T x u)) := by
    rw [hRHS]
    exact ((hasSum_ite_eq 0 _).add (hd.mul_left (𝔞 x))).add hRser
  show deriv (fun w => T (x.1, w, x.2.2) u) x.2.1 + 𝔞 x * u * deriv (T x) u = _
  refine hL.unique (hR.congr_fun ?_)
  intro n
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp [td, d, hc0]
    · simp [td, d, ht1, hc0, hc1, Finset.sum_range_succ]
  · rw [hG n hn]
    simp only [td, d, if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega), zero_add]
    have hcast : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    ring


/-- The fiber change on one polygon around an actual small graph, from the bounds of the
linearized slope, of the quadratic remainder and of the graph equation.
Source: `06-additive.tex:236–245,356–364`. -/
theorem lateral_fiber_slice (S : AdditiveASpec) (G : AdditiveLateralGeometry)
    (hG : StandardGeometry G) (ρ η : ℝ) (upper : Bool) (q R : ℝ) (hq : G.threshold < q)
    (hR : 4 * q < R) (hfield : LateralFieldRoom S G ρ η) {graph : AdditiveLateralPoint S → ℂ}
    (hg : AnalyticOnNhd ℂ graph (additiveAParameterDomain G S ρ η upper q R))
    (hgs : ∀ x ∈ additiveAParameterDomain G S ρ η upper q R, ‖graph x‖ ≤ S.stateRadius / 128)
    (hgeq : ∀ x ∈ additiveAParameterDomain G S ρ η upper q R,
      HasDerivAt (fun w => graph (x.1, w, x.2.2)) (additiveAEquation G S upper q R x (graph x))
        x.2.1)
    {E₀ : ℝ} (hE : ∀ x ∈ additiveAParameterDomain G S ρ η upper q R,
      ‖additiveAEquation G S upper q R x (graph x)‖ ≤ E₀)
    (hslope : ∀ x ∈ additiveAParameterDomain G S ρ η upper q R,
      ‖additiveALinearSlope G S upper q R x (graph x) - S.sign‖ ≤ 1 / 64)
    (hrem : ∀ x ∈ additiveAParameterDomain G S ρ η upper q R,
      ∀ y ∈ Metric.ball (0 : ℂ) (9 * S.stateRadius / 20),
        ‖fiberRemainder S G upper q R graph x y‖ ≤ S.stateRadius / 1200)
    (hgdiff : ∀ x ∈ additiveAParameterDomain G S ρ η upper q R,
      HasDerivAt (fun v => additiveAFieldValue G S upper q R x v)
        (additiveAStateSlope G S upper q R x (graph x)) (graph x)) :
    Nonempty (FiberSlice S G ρ η upper q R graph) := by
  classical
  set U := additiveAParameterDomain G S ρ η upper q R with hUdef
  have hrS := S.stateRadius_positive
  obtain ⟨t, ht0, ht1, ht_an, hode, hzero, htb, hFb⟩ := lateral_fiber_coefficients S G hG ρ η
    upper q R hq hR hfield hg hgs (C := S.stateRadius / 1200) (by positivity) hslope hrem
  set θ : ℝ := 15 / 14 * (20 / (9 * S.stateRadius)) with hθ
  set μ := fiberMajorant 15 (S.stateRadius / 1200) θ with hμ
  obtain ⟨hμnn, hμ1, hμsum2, hμtail⟩ := lateralFiberMajorant_facts hrS
  set s : ℝ := S.stateRadius / 8 with hs
  set r4 : ℝ := S.stateRadius / 4 with hr4
  have hs0 : 0 < s := by positivity
  have hr40 : 0 < r4 := by positivity
  set N : ℕ → ℝ := fun m => (15 / 14) ^ (m - 1) * μ m with hN
  have hNdef : ∀ m, lateralFiberMajorant S.stateRadius m = N m := fun m => rfl
  have hNnn : ∀ m, 0 ≤ N m := fun m => by have := hμnn m; positivity
  have hμsum : Summable (fun m => μ m * r4 ^ m) := (summable_nat_add_iff 2).mp hμsum2
  -- comparison of the majorant at s with the majorant sequence at r4
  have hcmp : ∀ m : ℕ, 1 ≤ m → (m : ℝ) * (N m * s ^ m) ≤ μ m * r4 ^ m ∧ N m * s ^ m ≤ μ m * r4 ^ m := by
    intro m hm
    have hsr : s = r4 / 2 := by rw [hs, hr4]; ring
    have hkey : N m * s ^ m = (14 / 15) * ((15 / 28) ^ m * (μ m * r4 ^ m)) := by
      rw [hN, hsr]
      simp only
      have : (15 / 14 : ℝ) ^ (m - 1) = (14 / 15) * (15 / 14) ^ m := by
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [Nat.add_sub_cancel, pow_succ]; ring
      rw [this, div_pow]
      have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp
      rw [show (15 / 28 : ℝ) = 15 / 14 * (1 / 2) by norm_num, mul_pow, div_pow 15 14]
      field_simp
      rw [div_pow]
      field_simp
      rw [mul_assoc, ← mul_pow]; norm_num
    have hμr := mul_nonneg (hμnn m) (pow_nonneg hr40.le m)
    have h1 := natCast_mul_pow_le_one m
    have hp : (15 / 28 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpos : (0 : ℝ) ≤ (15 / 28) ^ m := by positivity
    constructor
    · rw [hkey]
      have : (m : ℝ) * (15 / 28) ^ m * (μ m * r4 ^ m) ≤ 1 * (μ m * r4 ^ m) :=
        mul_le_mul_of_nonneg_right h1 hμr
      nlinarith
    · rw [hkey]; nlinarith
  -- bounds for every order
  obtain ⟨hZopen, hΩopen, hAopen, -, -⟩ := lateral_field_analytic S G ρ η upper q R hq hR hfield
  have hUopen : IsOpen U := hZopen.prod (hΩopen.prod hAopen)
  set Bm : ℕ → ℝ := fun m => if m = 0 then S.stateRadius / 128 else N m with hBm
  have hBt : ∀ m, ∀ x ∈ U, ‖t m x‖ ≤ Bm m := by
    intro m x hx
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp only [hBm, if_true, ht0]; exact hgs x hx
    · simp only [hBm, if_neg (show m ≠ 0 by omega)]; exact htb m h x hx
  have hBsum : Summable (fun m => Bm m * s ^ m) := by
    refine (summable_nat_add_iff 1).mp ?_
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_)
      ((summable_nat_add_iff 1).mpr hμsum)
    · simp only [hBm, if_neg (show m + 1 ≠ 0 by omega)]
      have := hNnn (m + 1); positivity
    · simp only [hBm, if_neg (show m + 1 ≠ 0 by omega)]
      exact (hcmp (m + 1) (by omega)).2
  have hsumx : ∀ x ∈ U, Summable (fun m => ‖t m x‖ * s ^ m) := fun x hx =>
    Summable.of_nonneg_of_le (fun m => by positivity)
      (fun m => mul_le_mul_of_nonneg_right (hBt m x hx) (by positivity)) hBsum
  let T : AdditiveLateralPoint S → ℂ → ℂ := fun x u => ∑' m, t m x * u ^ m
  have hpsf := fun x (hx : x ∈ U) => power_series_facts hs0 (hsumx x hx)
  have hlin : ∀ x u, x ∈ U → ‖u‖ < s →
      deriv (fun w => T (x.1, w, x.2.2) u) x.2.1 +
        additiveALinearSlope G S upper q R x (graph x) * u * deriv (T x) u =
        additiveAEquation G S upper q R x (T x u) := by
    intro x u hx hu
    have hB : ∀ m : ℕ, 1 ≤ m → ∀ y ∈ U, (m : ℝ) * (‖t m y‖ * s ^ m) ≤ μ m * r4 ^ m := by
      intro m hm y hy
      have h1 := htb m hm y hy
      have h2 := (hcmp m hm).1
      have : (m : ℝ) * (‖t m y‖ * s ^ m) ≤ (m : ℝ) * (N m * s ^ m) := by
        gcongr
      linarith
    have hBF : ∀ m : ℕ, 2 ≤ m → ∀ y ∈ U,
        ‖fiberForcing (fiberTaylor S G upper q R graph) t m y‖ * s ^ m ≤ μ m * r4 ^ m := by
      intro m hm y hy
      exact (mul_le_mul_of_nonneg_right (hFb m hm y hy) (by positivity)).trans
        (hcmp m (by omega)).2
    have hμ0 : μ 0 = 0 := by rw [hμ, fiberMajorant, strongSeq_eq]; simp
    have hμtot : ∑' j, μ j * r4 ^ j < 9 * S.stateRadius / 20 := by
      rw [hμsum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hμsum).tsum_eq_zero_add]
      have hμ1' : μ 1 = 1 := hμ1
      simp only [hμ0, zero_mul, zero_add, pow_one, hμ1', one_mul]
      have h2 : ∑' m, μ (m + 1 + 1) * r4 ^ (m + 1 + 1) ≤ S.stateRadius / 32 := hμtail
      rw [hr4] at h2 ⊢
      linarith
    exact fiber_series_linearization S G hG ρ η upper q R hq hR hfield hg hgs hgeq hE hslope hrem
      hgdiff ht0 ht1 hode (B := fun m => μ m * r4 ^ m) (by simp [hμ0]) hB hBF hμsum hμtot x u hx hu
  refine ⟨⟨T, fun x m => t m x, ?_, fun m => ht_an m, fun x => ?_, fun x => ?_, ?_, ?_, ?_, ?_,
    ?_, hlin⟩⟩
  · exact (analyticOnNhd_tsum_pow hUopen hs0 ht_an hBt hBsum).mono
      (fun y hy => ⟨hy.1, mem_ball_zero_iff.mpr hy.2⟩)
  · simp [ht0]
  · simp [ht1]
  · intro x m hx
    rw [← iteratedDeriv_eq_iterate]
    exact ((hpsf x hx).2.1 m).symm
  · intro x u hx hu
    exact (hpsf x hx).1 u (mem_ball_zero_iff.mpr hu)
  · intro x m hx hm
    rw [hNdef]
    exact htb m (by omega) x hx
  · intro x u hx hu
    have hu' : u ∈ Metric.ball (0 : ℂ) s := mem_ball_zero_iff.mpr hu
    obtain ⟨hd, hds⟩ := (hpsf x hx).2.2 u hu'
    rw [hd.deriv]
    have hsplit := hds.summable.tsum_eq_zero_add
    rw [hsplit]
    simp only [zero_add, Nat.cast_one, one_mul, pow_zero, mul_one, ht1, add_sub_cancel_left]
    -- the tail is bounded by the majorant
    have hbd : ∀ m, ‖((m + 1 + 1 : ℕ) : ℂ) * t (m + 1 + 1) x * u ^ (m + 1)‖ ≤
        μ (m + 2) * r4 ^ (m + 2) / s := by
      intro m
      have hc := (hcmp (m + 2) (by omega)).1
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      have h1 : ‖t (m + 1 + 1) x‖ ≤ N (m + 2) := htb (m + 2) (by omega) x hx
      have h2 : ‖u‖ ^ (m + 1) ≤ s ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg _) hu.le _
      rw [le_div_iff₀ hs0]
      calc ((m + 1 + 1 : ℕ) : ℝ) * ‖t (m + 1 + 1) x‖ * ‖u‖ ^ (m + 1) * s
          ≤ ((m + 2 : ℕ) : ℝ) * N (m + 2) * s ^ (m + 1) * s := by
            have := hNnn (m + 2)
            gcongr
      _ = ((m + 2 : ℕ) : ℝ) * (N (m + 2) * s ^ (m + 2)) := by ring
      _ ≤ μ (m + 2) * r4 ^ (m + 2) := hc
    have hhs : HasSum (fun m => μ (m + 2) * r4 ^ (m + 2) / s)
        ((∑' m, μ (m + 2) * r4 ^ (m + 2)) / s) := hμsum2.hasSum.div_const s
    refine (tsum_of_norm_bounded hhs hbd).trans ?_
    rw [div_le_iff₀ hs0]
    have := hμtail
    rw [hs]; rw [hr4] at this
    linarith
  · intro z a m hz ha hm
    have hv : ((if S.sign = -1 then G.factor * R else -(G.factor * R) : ℝ) : ℂ) =
        ((-S.sign * (G.factor * R) : ℝ) : ℂ) := by
      rcases S.sign_choice with h | h
      · rw [if_pos h, h]; push_cast; ring
      · rw [if_neg (by rw [h]; norm_num), h]; push_cast; ring
    show t m _ = 0
    rw [hv]
    exact hzero m hm z a hz ha

end Hilbert16.AdditiveA
