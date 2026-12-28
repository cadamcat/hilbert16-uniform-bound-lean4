import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixBall
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.LogNormAlgebra
/-! # Full-domain bounds for independent jets of holomorphic additive prefix values -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Apply `additivePrefix_ball` with `W := exp t` and `s := t`. For its constants
`C₀, ε₀, M, c`, let `q := max 1 (((N : ℝ) + 1) * C₀ ^ (m + 1) / ε₀)`,
`A := log (max 1 M) + N * log q`, and `B := c + N * (c + m + 1)`.
The Cauchy radius is `r := ε₀ * exp (-c*t) / (C₀ * exp t)^(m+1)`.
Use `complexIndependentJet_bound_of_ball_local` with radius share `r / (N+1)` at
`x₀`. Its reciprocal is at most `q * exp ((c+m+1)*t)`, at least one after this
majorization. Raise the derivative count to `N` and the prefactor to `max 1 M`.
Take logarithms of the positive majorant, including `max 1` from `logPlusNorm`.
This proves the estimate on the full prefix domain without a band-side premise.
Source: `06-additive.tex:1279–1434,1534–1550`; `04-calculus.tex:280–313`. -/
theorem additivePrefix_holomorphicScaleBound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (j : ℕ) (hj : j ≤ m)
    (hlead : (additiveOuterLeadNode hmodel G).val < j)
    (hw : ¬ additiveWeightedBand hmodel G j) (α : Space j) (N : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ x₀ ∈ additivePrefixDomain hmodel X G sign j,
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
      ∀ t : ℝ, 0 ≤ t →
      (∀ l : Fin m, j ≤ l.val →
        ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
      (∀ l : Fin m, j ≤ l.val →
        |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        logPlusNorm (complexIndependentJet w
          (additivePrefixValue hmodel X G word sign j hj α) x₀) ≤ A + B * t := by
  obtain ⟨C₀, ε₀, M, c, hC₀, hε₀, hM, hc, hball⟩ :=
    additivePrefix_ball hmodel X G word sign j hj α hlead hw
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
  let frac : ℝ := ((N : ℝ) + 1) * C₀ ^ (m + 1) / ε₀
  let q : ℝ := max 1 frac
  let A : ℝ := Real.log (max 1 M) + (N : ℝ) * Real.log q
  let B : ℝ := c + (N : ℝ) * (c + (m : ℝ) + 1)
  have hq1 : 1 ≤ q := le_max_left _ _
  have hA : 0 ≤ A := by
    dsimp [A]
    exact add_nonneg (Real.log_nonneg (le_max_left 1 M))
      (mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg hq1))
  have hB : 0 ≤ B := by
    dsimp [B]
    have hcm : 0 ≤ c + (m : ℝ) + 1 := by linarith [hc]
    exact add_nonneg hc (mul_nonneg (Nat.cast_nonneg N) hcm)
  refine ⟨A, B, hA, hB, ?_⟩
  intro x₀ hx₀ hord t ht hscale hre w hw
  let f := additivePrefixValue hmodel X G word sign j hj α
  let R : ℝ := ε₀ * Real.exp (-(c * t)) / (C₀ * Real.exp t) ^ (m + 1)
  have hR : 0 < R := by
    dsimp [R]
    exact div_pos (mul_pos hε₀ (Real.exp_pos _))
      (pow_pos (mul_pos hC₀_pos (Real.exp_pos _)) _)
  have hpair := hball (Real.exp t) t (Real.one_le_exp ht) ht x₀ hx₀ hord hscale hre
  have hana : AnalyticOnNhd ℂ f (Metric.ball x₀ R) := hpair.1
  let δ : ℝ := R / ((N : ℝ) + 1)
  have hδ : 0 < δ := div_pos hR (by positivity)
  let Mball : ℝ := M * Real.exp (c * t)
  have hMball_nn : 0 ≤ Mball := mul_nonneg hM (Real.exp_nonneg _)
  have hbnd : ∀ x ∈ Metric.ball x₀ R, ‖f x‖ ≤ Mball := hpair.2
  have hx₀ball : x₀ ∈ Metric.ball x₀ (R - (w.length : ℝ) * δ) := by
    rw [Metric.mem_ball, dist_self]
    have hlt : (w.length : ℝ) < (N : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hw
    have hmul : (w.length : ℝ) * δ < R := by
      dsimp [δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith [mul_lt_mul_of_pos_right hlt hR]
    linarith
  have hjet : ‖complexIndependentJet w f x₀‖ ≤ Mball / δ ^ w.length :=
    complexIndependentJet_bound_of_ball_local hana hbnd w hδ hx₀ball
  have hdiv : Mball / δ ^ w.length = Mball * (1 / δ) ^ w.length := by
    rw [one_div_pow]; ring
  have h_inv : 1 / δ = frac * Real.exp ((c + (m : ℝ) + 1) * t) := by
    dsimp [δ, frac]
    rw [one_div_div]
    dsimp [R]
    rw [div_div_eq_mul_div, mul_pow, ← Real.exp_nat_mul t (m + 1), Real.exp_neg]
    have hexp : Real.exp ((m + 1) * t) * Real.exp (c * t) =
        Real.exp ((c + (m : ℝ) + 1) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← hexp]
    field_simp
    rw [Real.exp_eq_exp]
    push_cast
    ring
  let base : ℝ := q * Real.exp ((c + (m : ℝ) + 1) * t)
  have hbase1 : 1 ≤ base := by
    dsimp [base]
    exact one_le_mul_of_one_le_of_one_le hq1
      (Real.one_le_exp (mul_nonneg (by linarith [hc]) ht))
  have hrec_le : 1 / δ ≤ base := by
    rw [h_inv]
    exact mul_le_mul_of_nonneg_right (le_max_right 1 frac) (Real.exp_nonneg _)
  have hpow : (1 / δ) ^ w.length ≤ base ^ N :=
    (pow_le_pow_left₀ (one_div_nonneg.mpr hδ.le) hrec_le _).trans
      (pow_le_pow_right₀ hbase1 hw)
  have hpre : Mball ≤ max 1 M * Real.exp (c * t) := by
    dsimp [Mball]
    exact mul_le_mul_of_nonneg_right (le_max_right 1 M) (Real.exp_nonneg _)
  let maj : ℝ := max 1 M * Real.exp (c * t) * base ^ N
  have hnorm : ‖complexIndependentJet w f x₀‖ ≤ maj := by
    have hstep : ‖complexIndependentJet w f x₀‖ ≤ Mball * (1 / δ) ^ w.length := by
      rw [← hdiv]
      exact hjet
    exact hstep.trans
      (mul_le_mul hpre hpow (pow_nonneg (one_div_nonneg.mpr hδ.le) _) (hMball_nn.trans hpre))
  have hmaj1 : 1 ≤ maj := by
    dsimp [maj]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (le_max_left 1 M)
        (Real.one_le_exp (mul_nonneg hc ht)))
      (one_le_pow₀ hbase1)
  have hlogeq : Real.log maj = A + B * t := by
    dsimp [maj, base, A, B, q]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_exp]
    ring
  rw [logPlusNorm]
  exact (Real.log_le_log (by positivity) (max_le hmaj1 hnorm)).trans_eq hlogeq

end Hilbert16.AdditiveA
