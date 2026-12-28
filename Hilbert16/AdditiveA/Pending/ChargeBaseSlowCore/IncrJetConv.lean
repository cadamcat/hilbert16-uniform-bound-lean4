import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrAnalytic
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrAnchor
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrBound
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrJetDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # Convergence of the profile Taylor coefficients of the slow increment -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Cauchy's estimate for the `n`-th Taylor coefficient at the centre of a disc, for a function
holomorphic on the disc of twice the radius. -/
private lemma incrTaylor_cauchy_bound {f : ℂ → ℂ} {s M : ℝ} (n : ℕ) (hs : 0 < s)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 (2 * s)))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) s, ‖f z‖ ≤ M) :
    ‖iteratedDeriv n f 0‖ ≤ (n.factorial : ℝ) * M / s ^ n := by
  have hcl : closure (Metric.ball (0 : ℂ) s) ⊆ Metric.ball 0 (2 * s) :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hs
    ((hf.mono hcl).diffContOnCl) hM

/-- A polynomial factor is absorbed by half of an exponential decay rate. -/
private lemma incrTaylor_poly_exp {P c : ℝ} (hP : 0 < P) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 ≤ X →
      (1 + X) ^ P * Real.exp (-c * X) ≤ C * Real.exp (-(c / 2) * X) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + 2 * P / c := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = c / (2 * P) := ⟨_, rfl⟩
  have hPne : P ≠ 0 := hP.ne'
  have hcne : c ≠ 0 := hc.ne'
  have hM1 : 1 ≤ M := by
    rw [hM]
    have : 0 ≤ 2 * P / c := by positivity
    linarith
  have hMpos : 0 < M := by linarith
  have hMε : M * ε = 1 + ε := by
    rw [hM, hε]; field_simp; ring
  refine ⟨M ^ P, Real.rpow_pos_of_pos hMpos P, fun X hX => ?_⟩
  have h1 : 1 + X ≤ M * Real.exp (ε * X) := by
    have h2 : ε * X + 1 ≤ Real.exp (ε * X) := by linarith [Real.add_one_le_exp (ε * X)]
    have hεX : 0 ≤ ε * X := mul_nonneg (by rw [hε]; positivity) hX
    have h3 : 1 + X ≤ M * (ε * X + 1) := by
      have e : M * (ε * X + 1) = (M * ε) * X + M := by ring
      rw [e, hMε]
      nlinarith
    calc 1 + X ≤ M * (ε * X + 1) := h3
      _ ≤ M * Real.exp (ε * X) := mul_le_mul_of_nonneg_left h2 hMpos.le
  have h4 : (1 + X) ^ P ≤ M ^ P * Real.exp (c / 2 * X) := by
    calc (1 + X) ^ P ≤ (M * Real.exp (ε * X)) ^ P :=
          Real.rpow_le_rpow (by linarith) h1 hP.le
      _ = M ^ P * Real.exp (c / 2 * X) := by
          rw [Real.mul_rpow hMpos.le (Real.exp_pos _).le, ← Real.exp_mul]
          congr 2
          rw [hε]
          field_simp
  calc (1 + X) ^ P * Real.exp (-c * X)
        ≤ (M ^ P * Real.exp (c / 2 * X)) * Real.exp (-c * X) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = M ^ P * Real.exp (-(c / 2) * X) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring

/-- Dyadic brackets: for `R ≥ 1` some power of two lies in `[R, 2 R)`. -/
private lemma incrTaylor_dyadic_bracket {R : ℝ} (hR : 1 ≤ R) :
    ∃ k : ℕ, R ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k < 2 * R := by
  classical
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R (one_lt_two : (1 : ℝ) < 2)
  have hex : ∃ k : ℕ, R ≤ (2 : ℝ) ^ k := ⟨n, hn.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]
    norm_num
    linarith
  · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmin : ¬ R ≤ (2 : ℝ) ^ j := Nat.find_min hex (show j < Nat.find hex by omega)
    rw [not_le] at hmin
    rw [hj, pow_succ]
    linarith

/-- The profile Taylor coefficients of the slow increment converge to the infinite-anchor jets, exponentially in the anchor.
Proof sketch: for `‖q‖ < 2 R`, `1 ≤ R`, the entry is analytic in `z` on `‖z‖ < ρ_R := min (2 r) ((64 ‖q‖ / R)^{1/d})`
(`incrEntry_analytic`, the cap holds there), so the Cauchy estimate on `‖z‖ = ρ_R / 2` and `incrEntry_anchor` (the anchor hypothesis) (`R ≤ R' ≤ 2 R`, the cap at
`R'`) give `‖incrTaylor R - incrTaylor R'‖ ≤ A (1 + R)^P e^{-c R} (2/ρ_R)^α`, and `(2/ρ_R)^α ≤ C (1 + R)^α` (`‖q‖ ≥ 1`). Summing along
`R, 2^k, 2^{k+1}, …` (`2^k` the first power of two `≥ R`, ratio `≤ 2`) the sequence `incrTaylor (2^k)` is Cauchy, `incrJet` is its
limit (`limUnder` of a convergent sequence, `cauchySeq_tendsto_of_complete`, `tendsto_nhds_limUnder`), and the tail sum is
`≤ A' (1 + R)^{P + α} e^{-c R}`. Source: `06-additive.tex:978–1001`. -/
theorem incrTaylor_tendsto {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) (ε : ℝ) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    (∃ c A P' : ℝ, 0 < c ∧ 0 < A ∧ 0 < P' ∧
      ∀ (R R' : ℝ) (q z : ℂ) (w : ComplexSpace a), 1 ≤ R → R ≤ R' → R' ≤ 2 * R →
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room →
        ‖z‖ ^ d * R' < 128 * ‖q‖ →
          ‖incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w) - incrEntry P upper ε R' q z (additiveAComplexBoundedCLM C w)‖ ≤ A * (1 + R) ^ P' * Real.exp (-c * R)) →
    ∀ α : ℕ, ∃ Aα c P' : ℝ, 0 < Aα ∧ 0 < c ∧ 0 < P' ∧
      ∀ (R : ℝ) (q : ℂ) (w : ComplexSpace a), q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → 1 ≤ R →
        w ∈ room →
          ‖incrTaylor P upper ε R α q (additiveAComplexBoundedCLM C w) - incrJet P upper ε α q (additiveAComplexBoundedCLM C w)‖ ≤
            Aα * (1 + R) ^ P' * Real.exp (-c * R) := by
  intro d r room hEx α
  obtain ⟨c, Ac, P', hc, hAc, hP', hanch⟩ := hEx
  have hanal := incrEntry_analytic P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper ε
  have hd : 0 < d := additiveASlowDenominator_pos S
  have hr32 : (32 : ℝ) ≤ r := by
    have hr_def : r = 16 * (d : ℝ) + 32 := rfl
    rw [hr_def]
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have hqthr : ∀ q : ℂ, q ∈ additiveInnerRoom θ₀ α₀ upper → 3 ≤ ‖q‖ := by
    intro q hq
    have h1 : (1 : ℝ) ≤ max 1 L.geometry.threshold := le_max_left _ _
    have h2 : θ₀ < q.re := hq.1
    have h3 : q.re ≤ ‖q‖ := Complex.re_le_norm q
    linarith
  -- Neighbouring anchors in the window `[X, 2 X]`: Cauchy estimate on a disc of radius `1/(1+X)`.
  have hstep : ∀ (X X' : ℝ) (q : ℂ) (w : ComplexSpace a), 1 ≤ X → X ≤ X' → X' ≤ 2 * X →
      q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * X → w ∈ room →
      ‖incrTaylor P upper ε X α q (additiveAComplexBoundedCLM C w) -
          incrTaylor P upper ε X' α q (additiveAComplexBoundedCLM C w)‖ ≤
        Ac * (1 + X) ^ P' * Real.exp (-c * X) * (1 + X) ^ α := by
    intro X X' q w hX hXX' hX'X hq hqX hw
    have hq3 := hqthr q hq
    obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = 1 / (1 + X) := ⟨_, rfl⟩
    have hX1 : (0 : ℝ) < 1 + X := by linarith
    have hX1' : (1 + X) ≠ 0 := hX1.ne'
    have hsX : s * (1 + X) = 1 := by
      rw [hs_def, one_div]
      exact inv_mul_cancel₀ hX1'
    have hs : 0 < s := by
      rw [hs_def]
      exact div_pos one_pos hX1
    have hs2 : 2 * s ≤ 1 := by
      nlinarith [mul_nonneg hs.le (show (0 : ℝ) ≤ X - 1 by linarith)]
    have hsX1 : s * X < 1 := by nlinarith
    have hcap : ∀ Y : ℝ, X ≤ Y → Y ≤ 2 * X → ∀ z : ℂ, ‖z‖ < 2 * s →
        ‖z‖ ^ d * Y < 128 * ‖q‖ := by
      intro Y hXY hY2 z hz
      have hY0 : 0 ≤ Y := by linarith
      have hzd : ‖z‖ ^ d ≤ ‖z‖ :=
        pow_le_of_le_one (norm_nonneg z) (by linarith) (Nat.pos_iff_ne_zero.mp hd)
      calc ‖z‖ ^ d * Y ≤ ‖z‖ * Y := mul_le_mul_of_nonneg_right hzd hY0
        _ ≤ 2 * s * Y := mul_le_mul_of_nonneg_right hz.le hY0
        _ ≤ 2 * s * (2 * X) := mul_le_mul_of_nonneg_left hY2 (by linarith)
        _ < 4 := by nlinarith
        _ ≤ 128 * ‖q‖ := by linarith
    have hanY : ∀ Y : ℝ, X ≤ Y → Y ≤ 2 * X → ∀ z ∈ Metric.ball (0 : ℂ) (2 * s),
        AnalyticAt ℂ (fun z => incrEntry P upper ε Y q z (additiveAComplexBoundedCLM C w)) z := by
      intro Y hXY hY2 z hz
      have hzn : ‖z‖ < 2 * s := mem_ball_zero_iff.1 hz
      have hF := hanal Y (q, z, w)
        ⟨hq, show ‖q‖ < 2 * Y by linarith, show ‖z‖ < 2 * r by linarith, hw,
          hcap Y hXY hY2 z hzn⟩
      have hg : AnalyticAt ℂ (fun z : ℂ => ((q, z, w) : ℂ × ℂ × ComplexSpace a)) z :=
        analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
      exact AnalyticAt.comp (f := fun z : ℂ => ((q, z, w) : ℂ × ℂ × ComplexSpace a)) (x := z) hF hg
    have hdiff : DifferentiableOn ℂ
        (fun z => incrEntry P upper ε X q z (additiveAComplexBoundedCLM C w) -
          incrEntry P upper ε X' q z (additiveAComplexBoundedCLM C w))
        (Metric.ball 0 (2 * s)) := by
      intro z hz
      exact (((hanY X le_rfl (by linarith) z hz).sub
        (hanY X' hXX' hX'X z hz)).differentiableAt).differentiableWithinAt
    have hz0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * s) := Metric.mem_ball_self (by linarith)
    have hbd : ∀ z ∈ Metric.sphere (0 : ℂ) s,
        ‖incrEntry P upper ε X q z (additiveAComplexBoundedCLM C w) -
          incrEntry P upper ε X' q z (additiveAComplexBoundedCLM C w)‖ ≤
          Ac * (1 + X) ^ P' * Real.exp (-c * X) := by
      intro z hz
      have hzn : ‖z‖ = s := mem_sphere_zero_iff_norm.1 hz
      have hzs : ‖z‖ < 2 * s := by linarith
      exact hanch X X' q z w hX hXX' hX'X hq hqX (by linarith) hw (hcap X' hXX' hX'X z hzs)
    have hcau := incrTaylor_cauchy_bound (f := fun z =>
        incrEntry P upper ε X q z (additiveAComplexBoundedCLM C w) -
          incrEntry P upper ε X' q z (additiveAComplexBoundedCLM C w))
      (s := s) (M := Ac * (1 + X) ^ P' * Real.exp (-c * X)) α hs hdiff hbd
    have hsplit : iteratedDeriv α (fun z =>
        incrEntry P upper ε X q z (additiveAComplexBoundedCLM C w) -
          incrEntry P upper ε X' q z (additiveAComplexBoundedCLM C w)) 0 =
        iteratedDeriv α (fun z => incrEntry P upper ε X q z (additiveAComplexBoundedCLM C w)) 0 -
        iteratedDeriv α (fun z => incrEntry P upper ε X' q z (additiveAComplexBoundedCLM C w)) 0 :=
      iteratedDeriv_fun_sub ((hanY X le_rfl (by linarith) 0 hz0).contDiffAt)
        ((hanY X' hXX' hX'X 0 hz0).contDiffAt)
    have hkey : incrTaylor P upper ε X α q (additiveAComplexBoundedCLM C w) -
        incrTaylor P upper ε X' α q (additiveAComplexBoundedCLM C w) =
        iteratedDeriv α (fun z =>
          incrEntry P upper ε X q z (additiveAComplexBoundedCLM C w) -
            incrEntry P upper ε X' q z (additiveAComplexBoundedCLM C w)) 0 /
          (α.factorial : ℂ) := by
      rw [hsplit]
      unfold incrTaylor
      rw [sub_div]
    have hfac : (0 : ℝ) < (α.factorial : ℝ) := by positivity
    have hnorm : ‖incrTaylor P upper ε X α q (additiveAComplexBoundedCLM C w) -
        incrTaylor P upper ε X' α q (additiveAComplexBoundedCLM C w)‖ =
        ‖iteratedDeriv α (fun z =>
          incrEntry P upper ε X q z (additiveAComplexBoundedCLM C w) -
            incrEntry P upper ε X' q z (additiveAComplexBoundedCLM C w)) 0‖ /
          (α.factorial : ℝ) := by
      rw [hkey, norm_div]
      congr 1
      simp
    rw [hnorm]
    calc ‖iteratedDeriv α (fun z =>
            incrEntry P upper ε X q z (additiveAComplexBoundedCLM C w) -
              incrEntry P upper ε X' q z (additiveAComplexBoundedCLM C w)) 0‖ /
            (α.factorial : ℝ)
        ≤ ((α.factorial : ℝ) * (Ac * (1 + X) ^ P' * Real.exp (-c * X)) / s ^ α) /
            (α.factorial : ℝ) := by
          gcongr
      _ = Ac * (1 + X) ^ P' * Real.exp (-c * X) * (1 + X) ^ α := by
          rw [hs_def]
          field_simp
          rw [← mul_pow, one_div_mul_cancel hX1', one_pow]
  -- Absorb the polynomial factor into a half-rate exponential.
  obtain ⟨C1, hC1, hpoly⟩ := incrTaylor_poly_exp (P := P' + α) (c := c)
    (by have : (0 : ℝ) ≤ α := Nat.cast_nonneg α; linarith) hc
  have hpow : ∀ X : ℝ, 0 ≤ X →
      Ac * (1 + X) ^ P' * Real.exp (-c * X) * (1 + X) ^ α ≤
        Ac * C1 * Real.exp (-(c / 2) * X) := by
    intro X hX
    have h1 : (1 + X) ^ (P' + (α : ℝ)) = (1 + X) ^ P' * (1 + X) ^ α := by
      rw [Real.rpow_add (by linarith), Real.rpow_natCast]
    have h2 := hpoly X hX
    calc Ac * (1 + X) ^ P' * Real.exp (-c * X) * (1 + X) ^ α
        = Ac * ((1 + X) ^ (P' + (α : ℝ)) * Real.exp (-c * X)) := by
          rw [h1]
          ring
      _ ≤ Ac * (C1 * Real.exp (-(c / 2) * X)) := mul_le_mul_of_nonneg_left h2 hAc.le
      _ = Ac * C1 * Real.exp (-(c / 2) * X) := by ring
  have hr1 : Real.exp (-(c / 2)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hr1' : 0 < 1 - Real.exp (-(c / 2)) := by linarith
  have hACpos : 0 < Ac * C1 := mul_pos hAc hC1
  have hAα_nn : 0 ≤ Ac * C1 + Ac * C1 / (1 - Real.exp (-(c / 2))) :=
    add_nonneg hACpos.le (div_nonneg hACpos.le hr1'.le)
  refine ⟨Ac * C1 + Ac * C1 / (1 - Real.exp (-(c / 2))), c / 2, 1, ?_, half_pos hc, one_pos, ?_⟩
  · have := div_pos hACpos hr1'
    linarith
  intro R q w hq hqR hR1 hw
  obtain ⟨k0, hRk0, hk0⟩ := incrTaylor_dyadic_bracket hR1
  obtain ⟨X0, hX0⟩ : ∃ X0 : ℝ, X0 = (2 : ℝ) ^ k0 := ⟨_, rfl⟩
  rw [← hX0] at hRk0 hk0
  have hX01 : 1 ≤ X0 := by linarith
  have hpow2 : ∀ n : ℕ, (n : ℝ) + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      push_cast
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℂ, ∀ n : ℕ,
      u n = incrTaylor P upper ε ((2 : ℝ) ^ (n + k0)) α q (additiveAComplexBoundedCLM C w) :=
    ⟨_, fun n => rfl⟩
  have hXn : ∀ n : ℕ, (2 : ℝ) ^ (n + k0) = 2 ^ n * X0 := fun n => by
    rw [hX0, pow_add, mul_comm]
  have hXge : ∀ n : ℕ, X0 + n ≤ (2 : ℝ) ^ (n + k0) := by
    intro n
    rw [hXn n]
    have h2 := mul_le_mul_of_nonneg_left (hpow2 n) (by linarith : (0 : ℝ) ≤ X0)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_nonneg (sub_nonneg.2 hX01) hn0]
  have hexp_bd : ∀ n : ℕ, Real.exp (-(c / 2) * (2 : ℝ) ^ (n + k0)) ≤
      Real.exp (-(c / 2) * X0) * Real.exp (-(c / 2)) ^ n := by
    intro n
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 := mul_le_mul_of_nonneg_left (hXge n) (half_pos hc).le
    nlinarith
  have hstepn : ∀ n : ℕ, dist (u n) (u (n + 1)) ≤
      (Ac * C1 * Real.exp (-(c / 2) * X0)) * Real.exp (-(c / 2)) ^ n := by
    intro n
    have hXn1 : (2 : ℝ) ^ (n + 1 + k0) = 2 * (2 : ℝ) ^ (n + k0) := by
      rw [show n + 1 + k0 = (n + k0) + 1 by ring, pow_succ]
      ring
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hge : 1 ≤ (2 : ℝ) ^ (n + k0) := by linarith [hXge n]
    have hRn : R ≤ (2 : ℝ) ^ (n + k0) := by linarith [hXge n]
    have hqn : ‖q‖ < 2 * (2 : ℝ) ^ (n + k0) := by linarith
    have hs1 := hstep ((2 : ℝ) ^ (n + k0)) ((2 : ℝ) ^ (n + 1 + k0)) q w hge
      (by rw [hXn1]; linarith) (le_of_eq hXn1) hq hqn hw
    rw [dist_eq_norm, hu, hu]
    refine le_trans hs1 ?_
    refine le_trans (hpow ((2 : ℝ) ^ (n + k0)) (by linarith)) ?_
    calc Ac * C1 * Real.exp (-(c / 2) * (2 : ℝ) ^ (n + k0))
        ≤ Ac * C1 * (Real.exp (-(c / 2) * X0) * Real.exp (-(c / 2)) ^ n) :=
          mul_le_mul_of_nonneg_left (hexp_bd n) hACpos.le
      _ = (Ac * C1 * Real.exp (-(c / 2) * X0)) * Real.exp (-(c / 2)) ^ n := by ring
  -- The chain is Cauchy, so it has a limit, which is the infinite-anchor jet.
  have hcau : CauchySeq u :=
    cauchySeq_of_le_geometric (Real.exp (-(c / 2))) (Ac * C1 * Real.exp (-(c / 2) * X0)) hr1 hstepn
  obtain ⟨L', hL'⟩ := cauchySeq_tendsto_of_complete hcau
  have hdist := dist_le_of_le_geometric_of_tendsto₀ (Real.exp (-(c / 2)))
    (Ac * C1 * Real.exp (-(c / 2) * X0)) hr1 hstepn hL'
  have hL'' : Tendsto (fun n : ℕ => incrTaylor P upper ε ((2 : ℝ) ^ (n + k0)) α q
      (additiveAComplexBoundedCLM C w)) atTop (nhds L') := by
    have hfun : (fun n : ℕ => incrTaylor P upper ε ((2 : ℝ) ^ (n + k0)) α q
        (additiveAComplexBoundedCLM C w)) = u := funext fun n => (hu n).symm
    rw [hfun]
    exact hL'
  have hJ : incrJet P upper ε α q (additiveAComplexBoundedCLM C w) = L' := by
    have hf := (tendsto_add_atTop_iff_nat (f := fun k : ℕ => incrTaylor P upper ε
      ((2 : ℝ) ^ k) α q (additiveAComplexBoundedCLM C w)) k0).1 hL''
    unfold incrJet
    exact hf.limUnder_eq
  have hu0 : u 0 = incrTaylor P upper ε X0 α q (additiveAComplexBoundedCLM C w) := by
    rw [hu, hX0, zero_add]
  -- Distance from the anchor `X0 ∈ [R, 2 R)` to the limit.
  have hB : ‖incrTaylor P upper ε X0 α q (additiveAComplexBoundedCLM C w) - L'‖ ≤
      Ac * C1 / (1 - Real.exp (-(c / 2))) * Real.exp (-(c / 2) * R) := by
    rw [← hu0, ← dist_eq_norm]
    refine le_trans hdist ?_
    have hexpR : Real.exp (-(c / 2) * X0) ≤ Real.exp (-(c / 2) * R) := by
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hRk0 (half_pos hc).le
      linarith
    calc Ac * C1 * Real.exp (-(c / 2) * X0) / (1 - Real.exp (-(c / 2)))
        = Ac * C1 / (1 - Real.exp (-(c / 2))) * Real.exp (-(c / 2) * X0) := by ring
      _ ≤ Ac * C1 / (1 - Real.exp (-(c / 2))) * Real.exp (-(c / 2) * R) :=
          mul_le_mul_of_nonneg_left hexpR (div_nonneg hACpos.le hr1'.le)
  have hA1 := hstep R X0 q w hR1 hRk0 (by linarith) hq hqR hw
  have hA1' := le_trans hA1 (hpow R (by linarith))
  have htri := norm_add_le
    (incrTaylor P upper ε R α q (additiveAComplexBoundedCLM C w) -
      incrTaylor P upper ε X0 α q (additiveAComplexBoundedCLM C w))
    (incrTaylor P upper ε X0 α q (additiveAComplexBoundedCLM C w) - L')
  rw [sub_add_sub_cancel] at htri
  rw [hJ, Real.rpow_one]
  have hexp_pos := Real.exp_pos (-(c / 2) * R)
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hsum : ‖incrTaylor P upper ε R α q (additiveAComplexBoundedCLM C w) -
        incrTaylor P upper ε X0 α q (additiveAComplexBoundedCLM C w)‖ +
      ‖incrTaylor P upper ε X0 α q (additiveAComplexBoundedCLM C w) - L'‖ ≤
      (Ac * C1 + Ac * C1 / (1 - Real.exp (-(c / 2)))) * Real.exp (-(c / 2) * R) := by
    have e : (Ac * C1 + Ac * C1 / (1 - Real.exp (-(c / 2)))) * Real.exp (-(c / 2) * R) =
        Ac * C1 * Real.exp (-(c / 2) * R) + Ac * C1 / (1 - Real.exp (-(c / 2))) * Real.exp (-(c / 2) * R) := by
      ring
    rw [e]
    linarith
  have hfinal : (Ac * C1 + Ac * C1 / (1 - Real.exp (-(c / 2)))) * Real.exp (-(c / 2) * R) ≤
      (Ac * C1 + Ac * C1 / (1 - Real.exp (-(c / 2)))) * (1 + R) * Real.exp (-(c / 2) * R) := by
    have hle : Real.exp (-(c / 2) * R) * 1 ≤ Real.exp (-(c / 2) * R) * (1 + R) := by
      apply mul_le_mul_of_nonneg_left _ hexp_pos.le
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hle hAα_nn]
  exact le_trans (le_trans htri hsum) hfinal

end Hilbert16.AdditiveA
