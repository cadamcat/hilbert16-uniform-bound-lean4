import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.CauchyCenterDerivatives
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.DoubleBinJetBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RealPartBallDerivatives
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
/-! # Logarithmic jet growth for two bin coordinates -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint

/-- Convert an exponential norm envelope into a logarithmic affine bound. -/
private lemma logPlusNorm_le_affine {z : ℂ} {F B t : ℝ}
    (_hF : 0 ≤ F) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hz : ‖z‖ ≤ F * Real.exp (B * t)) :
    logPlusNorm z ≤ Real.log (max 1 F) + B * t := by
  have hexp1 : (1 : ℝ) ≤ Real.exp (B * t) := Real.one_le_exp (mul_nonneg hB ht)
  have hmax1 : (1 : ℝ) ≤ max 1 F := le_max_left _ _
  have hmaxpos : 0 < max 1 F := lt_of_lt_of_le zero_lt_one hmax1
  have hscaled : ‖z‖ ≤ max 1 F * Real.exp (B * t) :=
    hz.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
  have hmaxle : max 1 ‖z‖ ≤ max 1 F * Real.exp (B * t) := by
    refine max_le ?_ hscaled
    calc
      (1 : ℝ) = 1 * 1 := by rw [one_mul]
      _ ≤ max 1 F * Real.exp (B * t) :=
        mul_le_mul hmax1 hexp1 zero_le_one hmaxpos.le
  unfold logPlusNorm
  calc
    Real.log (max 1 ‖z‖) ≤ Real.log (max 1 F * Real.exp (B * t)) :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmaxle
    _ = Real.log (max 1 F) + Real.log (Real.exp (B * t)) :=
      Real.log_mul (ne_of_gt hmaxpos) (Real.exp_ne_zero _)
    _ = Real.log (max 1 F) + B * t := by rw [Real.log_exp]

/-- Set `R := ρ*exp(-c*t)`, `D₀ := max 1 (2*(N+1)/ρ)`, and
`D := D₀*exp(c*t)`. Real Cauchy estimates give the term derivatives
bounded by `M*exp(C*t)*D^r` and the positive real-part derivatives of
both coordinates bounded by `D^r`. Restrict the ball to a neighbourhood
where both real-part motions are below `1/2`. Apply the double-bin jet
bound there. Its envelope is `F*exp((C+N*c)*t)`; logarithms give the
claim with `A := log(max 1 F)` and `B := C+N*c`.
Source: `06-additive.tex:1279–1384,1436–1450`; `04-calculus.tex:280–313`. -/
theorem doubleBinWindow_logPlusNorm_bound_of_analytic_balls
    (N : ℕ) (ρ M c C : ℝ) (hρ : 0 < ρ) (hM : 1 ≤ M) (hc : 0 ≤ c) (hC : 0 ≤ C) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (d : ℕ) (LQ Lq : ComplexSpace d → ℂ)
        (term : ℤ → ℤ → ComplexSpace d → ℂ) (x : ComplexSpace d) (t : ℝ), 0 ≤ t →
        AnalyticOnNhd ℂ LQ (Metric.ball x (ρ * Real.exp (-(c * t)))) →
        AnalyticOnNhd ℂ Lq (Metric.ball x (ρ * Real.exp (-(c * t)))) →
        (∀ y ∈ Metric.ball x (ρ * Real.exp (-(c * t))), ‖LQ y - LQ x‖ ≤ 1) →
        (∀ y ∈ Metric.ball x (ρ * Real.exp (-(c * t))), ‖Lq y - Lq x‖ ≤ 1) →
        (∀ p ∈ Finset.Icc (⌊(LQ x).re⌋ - 1) (⌊(LQ x).re⌋ + 2),
          ∀ q ∈ Finset.Icc (⌊(Lq x).re⌋ - 1) (⌊(Lq x).re⌋ + 2),
            AnalyticOnNhd ℂ (term p q) (Metric.ball x (ρ * Real.exp (-(c * t)))) ∧
              ∀ y ∈ Metric.ball x (ρ * Real.exp (-(c * t))),
                ‖term p q y‖ ≤ M * Real.exp (C * t)) →
        ∀ word : List (ComplexDerivativeSlot d), word.length ≤ N →
          logPlusNorm (complexIndependentJet word
            (fun y => ∑ᶠ p : ℤ, (binBump ((LQ y).re - p) : ℂ) *
              ∑ᶠ q : ℤ, (binBump ((Lq y).re - q) : ℂ) * term p q y) x) ≤ A + B * t := by
  obtain ⟨Cbin, hCbin, hdouble⟩ := exists_doubleBinWindow_independentJet_bound N
  let K : ℝ := max 1 (2 * ((N : ℝ) + 1) / ρ)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 ≤ K := le_trans zero_le_one hK1
  let Ftot : ℝ := Cbin * M * K ^ N
  have hFtot : 0 ≤ Ftot := by
    dsimp [Ftot]
    have hKN : 0 ≤ K ^ N := pow_nonneg hK0 N
    positivity
  let A : ℝ := Real.log (max 1 Ftot)
  let Bcoef : ℝ := C + (N : ℝ) * c
  have hA : 0 ≤ A := by
    dsimp [A]
    rw [← Real.log_one]
    exact Real.log_le_log zero_lt_one (le_max_left _ _)
  have hBcoef : 0 ≤ Bcoef := by
    dsimp [Bcoef]
    positivity
  refine ⟨A, Bcoef, hA, hBcoef, ?_⟩
  intro d LQ Lq term x t ht hLQ hLq hoscQ hoscl hterm word hlen
  let R : ℝ := ρ * Real.exp (-(c * t))
  have hR : 0 < R := mul_pos hρ (Real.exp_pos _)
  have hxR : x ∈ Metric.ball x R := Metric.mem_ball_self hR

  have hLQcont : ContinuousAt (fun y => (LQ y).re) x := by
    have hLQat : AnalyticAt ℂ LQ x := hLQ x hxR
    change ContinuousAt (Complex.reCLM ∘ LQ) x
    exact Complex.reCLM.continuous.continuousAt.comp hLQat.continuousAt
  have hLqcont : ContinuousAt (fun y => (Lq y).re) x := by
    have hLqat : AnalyticAt ℂ Lq x := hLq x hxR
    change ContinuousAt (Complex.reCLM ∘ Lq) x
    exact Complex.reCLM.continuous.continuousAt.comp hLqat.continuousAt
  obtain ⟨εQ, hεQ, hnearQ⟩ :=
    Metric.continuousAt_iff.mp hLQcont (1 / 2) (by norm_num)
  obtain ⟨εq, hεq, hnearq⟩ :=
    Metric.continuousAt_iff.mp hLqcont (1 / 2) (by norm_num)
  let ε : ℝ := min R (min εQ εq)
  have hε : 0 < ε := lt_min hR (lt_min hεQ hεq)
  have hεR : ε ≤ R := min_le_left _ _
  have hεQ' : ε ≤ εQ := (min_le_right R _).trans (min_le_left _ _)
  have hεq' : ε ≤ εq := (min_le_right R _).trans (min_le_right _ _)
  let U : Set (ComplexSpace d) := Metric.ball x ε
  have hU : U ⊆ Metric.ball x R := by
    intro y hy
    exact Metric.ball_subset_ball hεR hy
  have hxU : x ∈ U := Metric.mem_ball_self hε
  have hmotionQ : ∀ y ∈ U, |(LQ y).re - (LQ x).re| < 1 / 2 := by
    intro y hy
    have hy' : dist y x < εQ := by
      have hyball : dist y x < ε := Metric.mem_ball.mp hy
      exact hyball.trans_le hεQ'
    simpa only [Real.dist_eq] using hnearQ hy'
  have hmotionq : ∀ y ∈ U, |(Lq y).re - (Lq x).re| < 1 / 2 := by
    intro y hy
    have hy' : dist y x < εq := by
      have hyball : dist y x < ε := Metric.mem_ball.mp hy
      exact hyball.trans_le hεq'
    simpa only [Real.dist_eq] using hnearq hy'

  let D : ℝ := K * Real.exp (c * t)
  have hD1 : 1 ≤ D := by
    have hexp : 1 ≤ Real.exp (c * t) := Real.one_le_exp (mul_nonneg hc ht)
    dsimp [D]
    calc
      (1 : ℝ) = 1 * 1 := by rw [one_mul]
      _ ≤ K * Real.exp (c * t) := mul_le_mul hK1 hexp zero_le_one hK0
  let Mt : ℝ := M * Real.exp (C * t)
  have hMt : 0 ≤ Mt := by
    dsimp [Mt]
    positivity
  have hratio : 2 * ((N : ℝ) + 1) / R ≤ D := by
    have hrewrite : 2 * ((N : ℝ) + 1) / R =
        (2 * ((N : ℝ) + 1) / ρ) * Real.exp (c * t) := by
      rw [show R = ρ * Real.exp (-(c * t)) from rfl, Real.exp_neg]
      field_simp [hρ.ne', (Real.exp_pos (c * t)).ne']
    rw [hrewrite]
    dsimp [D]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

  have hLQcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (LQ y).re) U :=
    Complex.reCLM.contDiff.fun_comp_contDiffOn
      (((hLQ.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace).mono hU)
  have hLqcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (Lq y).re) U :=
    Complex.reCLM.contDiff.fun_comp_contDiffOn
      (((hLq.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace).mono hU)
  have hQder : ∀ r : ℕ, 1 ≤ r → r ≤ N →
      ‖iteratedFDeriv ℝ r (fun y => (LQ y).re) x‖ ≤ D ^ r := by
    intro r hr hrN
    have hder := realPart_iteratedFDeriv_bound_of_analytic_ball
      hR zero_le_one hLQ hoscQ N r hr hrN
    exact hder.trans (by
      simpa only [one_mul] using pow_le_pow_left₀ (by positivity) hratio r)
  have hqder : ∀ r : ℕ, 1 ≤ r → r ≤ N →
      ‖iteratedFDeriv ℝ r (fun y => (Lq y).re) x‖ ≤ D ^ r := by
    intro r hr hrN
    have hder := realPart_iteratedFDeriv_bound_of_analytic_ball
      hR zero_le_one hLq hoscl N r hr hrN
    exact hder.trans (by
      simpa only [one_mul] using pow_le_pow_left₀ (by positivity) hratio r)
  have htermder :
      ∀ p ∈ Finset.Icc (⌊(LQ x).re⌋ - 1) (⌊(LQ x).re⌋ + 2),
        ∀ q ∈ Finset.Icc (⌊(Lq x).re⌋ - 1) (⌊(Lq x).re⌋ + 2),
          ContDiffOn ℝ (⊤ : ℕ∞) (term p q) U ∧
            ∀ r : ℕ, r ≤ N →
              ‖iteratedFDeriv ℝ r (term p q) x‖ ≤ Mt * D ^ r := by
    intro p hp q hq
    obtain ⟨hana_pq, hbound_pq⟩ := hterm p hp q hq
    refine ⟨((hana_pq.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace).mono hU,
      ?_⟩
    intro r hrN
    have hderiv := real_iteratedFDeriv_center_bound N hR hMt hana_pq
      (by simpa [Mt] using hbound_pq) r hrN
    refine hderiv.trans (mul_le_mul_of_nonneg_left ?_ hMt)
    exact pow_le_pow_left₀ (by positivity) hratio r

  have hjet := hdouble d U (fun y => (LQ y).re) (fun y => (Lq y).re) term x Mt D
    Metric.isOpen_ball hxU hLQcd hLqcd hMt hD1 hmotionQ hmotionq hQder hqder
    htermder word hlen
  have hgrow : Cbin * Mt * D ^ N ≤ Ftot * Real.exp (Bcoef * t) := by
    have hexpN : (Real.exp (c * t)) ^ N = Real.exp ((N : ℝ) * c * t) := by
      rw [← Real.exp_nat_mul (c * t) N]
      congr 1
      ring
    have hDN : D ^ N = K ^ N * Real.exp ((N : ℝ) * c * t) := by
      rw [show D = K * Real.exp (c * t) from rfl, mul_pow, hexpN]
    have hexp_merge :
        Real.exp (C * t) * Real.exp ((N : ℝ) * c * t) = Real.exp (Bcoef * t) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [Bcoef]
      ring
    have hprod :
        Cbin * (M * Real.exp (C * t)) * (K ^ N * Real.exp ((N : ℝ) * c * t)) =
          (Cbin * M * K ^ N) *
            (Real.exp (C * t) * Real.exp ((N : ℝ) * c * t)) := by
      ring
    rw [show Mt = M * Real.exp (C * t) from rfl, hDN, hprod, hexp_merge,
      show Ftot = Cbin * M * K ^ N from rfl]
  exact logPlusNorm_le_affine hFtot hBcoef ht (hjet.trans hgrow)

end Hilbert16.AdditiveA
