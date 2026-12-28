import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.AnalyticBallRealDerivatives
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BinWindowJetBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RealPartBallDerivatives
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
/-! # Logarithmic jet bounds for bin sums on moving analytic balls -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint

/-- The centre stays inside the ball that remains after giving each of the `N`
derivative orders a share `R / (N + 1)` of the radius. -/
private lemma center_mem_cauchy_ball {d : ℕ} {x : ComplexSpace d} {R : ℝ}
    (hR : 0 < R) {N r : ℕ} (hrN : r ≤ N) :
    x ∈ Metric.ball x (R - (r : ℝ) * (R / ((N : ℝ) + 1))) := by
  rw [Metric.mem_ball, dist_self]
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hr : (r : ℝ) < (N : ℝ) + 1 := by
    have hrle : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast hrN
    linarith
  have hmul : (r : ℝ) * R < ((N : ℝ) + 1) * R := mul_lt_mul_of_pos_right hr hR
  have hdiv : (r : ℝ) * R / ((N : ℝ) + 1) < R := by
    rw [div_lt_iff₀ hN1]
    linarith
  have heq : (r : ℝ) * (R / ((N : ℝ) + 1)) = (r : ℝ) * R / ((N : ℝ) + 1) := by
    field_simp [hN1.ne']
  linarith

/-- Real Cauchy estimate on a ball, with one radius share per derivative order. -/
private lemma norm_iteratedFDeriv_on_ball_le {d : ℕ}
    {f : ComplexSpace d → ℂ} {x : ComplexSpace d} {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M)
    (hana : AnalyticOnNhd ℂ f (Metric.ball x R))
    (hbound : ∀ y ∈ Metric.ball x R, ‖f y‖ ≤ M)
    {N r : ℕ} (hrN : r ≤ N) :
    ‖iteratedFDeriv ℝ r f x‖ ≤ M * (2 * ((N : ℝ) + 1) / R) ^ r := by
  let δ : ℝ := R / ((N : ℝ) + 1)
  have hδ : 0 < δ := div_pos hR (by positivity)
  have hx : x ∈ Metric.ball x (R - (r : ℝ) * δ) := by
    simpa [δ] using center_mem_cauchy_ball (x := x) hR hrN
  have hder :=
    real_iteratedFDeriv_bound_of_analytic_ball (δ := δ) hM hδ hana hbound r hx
  have hδeq : 2 / δ = 2 * ((N : ℝ) + 1) / R := by
    unfold δ
    field_simp [hR.ne']
  rw [hδeq] at hder
  exact hder

/-- Positive real derivatives of the real part. Subtract the centre value, apply the
real Cauchy estimate, and postcompose with `Complex.reCLM`, whose operator norm is one.
Positive-order derivatives ignore the subtracted constant. -/
private lemma norm_iteratedFDeriv_realPart_le {d : ℕ}
    {f : ComplexSpace d → ℂ} {x : ComplexSpace d} {R : ℝ}
    (hR : 0 < R) (hana : AnalyticOnNhd ℂ f (Metric.ball x R))
    (hbound : ∀ y ∈ Metric.ball x R, ‖f y - f x‖ ≤ 1)
    {N r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N) :
    ‖iteratedFDeriv ℝ r (fun y => (f y).re) x‖ ≤ (2 * ((N : ℝ) + 1) / R) ^ r := by
  let δ : ℝ := R / ((N : ℝ) + 1)
  have hδ : 0 < δ := div_pos hR (by positivity)
  let g : ComplexSpace d → ℂ := fun y => f y - f x
  have hana_g : AnalyticOnNhd ℂ g (Metric.ball x R) := hana.sub analyticOnNhd_const
  have hbound_g : ∀ y ∈ Metric.ball x R, ‖g y‖ ≤ (1 : ℝ) := by
    intro y hy
    simpa [g] using hbound y hy
  have hx : x ∈ Metric.ball x (R - (r : ℝ) * δ) := by
    simpa [δ] using center_mem_cauchy_ball (x := x) hR hrN
  have hgder :=
    real_iteratedFDeriv_bound_of_analytic_ball (M := (1 : ℝ)) (δ := δ)
      zero_le_one hδ hana_g hbound_g r hx
  have hfcd : ContDiffAt ℝ (⊤ : ℕ∞) f x :=
    ((hana x (Metric.mem_ball_self hR)).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hn :
      iteratedFDeriv ℝ r (fun _ : ComplexSpace d => f x) x = 0 := by
    simpa using congrFun
      (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.one_le_iff_ne_zero.mp hr) (f x)) x
  have hgeq : iteratedFDeriv ℝ r g x = iteratedFDeriv ℝ r f x := by
    have hgfun : g = f - fun _ : ComplexSpace d => f x := by
      ext y
      rfl
    rw [hgfun, iteratedFDeriv_sub_apply
      (hfcd.of_le (WithTop.coe_le_coe.mpr (le_top : (r : ℕ∞) ≤ ⊤))) contDiffAt_const,
      hn, sub_zero]
  have hre : (fun y => (f y).re) = Complex.reCLM ∘ f := by
    ext y
    simp [Complex.reCLM_apply]
  have hreNorm : ‖Complex.reCLM‖ ≤ 1 :=
    Complex.reCLM.opNorm_le_bound zero_le_one fun z => by
      simpa [Complex.reCLM_apply] using Complex.abs_re_le_norm z
  have hnorm := Complex.reCLM.norm_iteratedFDeriv_comp_left (f := f) hfcd (n := r)
    (WithTop.coe_le_coe.mpr (le_top : (r : ℕ∞) ≤ ⊤))
  rw [hre]
  calc
    ‖iteratedFDeriv ℝ r (Complex.reCLM ∘ f) x‖
        ≤ ‖Complex.reCLM‖ * ‖iteratedFDeriv ℝ r f x‖ := hnorm
    _ ≤ 1 * ‖iteratedFDeriv ℝ r f x‖ :=
      mul_le_mul_of_nonneg_right hreNorm (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ r g x‖ := by rw [one_mul, ← hgeq]
    _ ≤ 1 * (2 / δ) ^ r := hgder
    _ = (2 * ((N : ℝ) + 1) / R) ^ r := by
      rw [one_mul]
      congr 1
      unfold δ
      field_simp [hR.ne']

/-- `‖z‖ ≤ F exp(B t)` with `F, B, t` nonnegative gives
`logPlusNorm z ≤ log (max 1 F) + B t`. -/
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

/-- Put `R := rho * exp(-c*t)`, `delta := R/(N+1)`, and
`D := max 1 (2*(N+1)/rho) * exp(c*t)`. The real Cauchy estimate
bounds the derivatives of every frozen term by `M*exp(C*t)*D^r`.
`realPart_iteratedFDeriv_bound_of_analytic_ball` gives `D^r` for
positive derivatives of the bin coordinate. Apply
`binWindow_independentJet_bound` on the analytic ball. Its norm bound
is `F*exp((C+N*c)*t)` for a fixed nonnegative `F`; take logarithms
after replacing `F` by `max 1 F`.
Source: `06-additive.tex:1436–1450`; `07-regular.tex:459–477`;
`04-calculus.tex:90–109,280–313`. -/
theorem binWindow_logPlusNorm_bound_of_analytic_balls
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
            (fun y => ∑ᶠ p : ℤ, (binBump ((L y).re - p) : ℂ) * term p y) x) ≤ A + B * t := by
  obtain ⟨F, hF, hbin⟩ := binWindow_independentJet_bound N
  let K : ℝ := max 1 (2 * ((N : ℝ) + 1) / ρ)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 ≤ K := le_trans zero_le_one hK1
  let Ftot : ℝ := F * M * K ^ N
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
  intro d L term x t ht hana hosc hterm word hlen
  let R : ℝ := ρ * Real.exp (-(c * t))
  have hR : 0 < R := mul_pos hρ (Real.exp_pos _)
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
  have hLcont : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (L y).re) (Metric.ball x R) :=
    Complex.reCLM.contDiff.fun_comp_contDiffOn
      ((hana.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace)
  have hLder : ∀ r : ℕ, 1 ≤ r → r ≤ N →
      ‖iteratedFDeriv ℝ r (fun y => (L y).re) x‖ ≤ D ^ r := by
    intro r hr hrN
    exact (norm_iteratedFDeriv_realPart_le hR hana hosc hr hrN).trans
      (pow_le_pow_left₀ (by positivity) hratio r)
  have htermder : ∀ p ∈ Finset.Icc (⌊(L x).re⌋ - 1) (⌊(L x).re⌋ + 2),
      ContDiffOn ℝ (⊤ : ℕ∞) (term p) (Metric.ball x R) ∧
        ∀ r : ℕ, r ≤ N → ‖iteratedFDeriv ℝ r (term p) x‖ ≤ Mt * D ^ r := by
    intro p hp
    obtain ⟨hana_p, hbound_p⟩ := hterm p hp
    refine ⟨(hana_p.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace, ?_⟩
    intro r hrN
    have hderiv := norm_iteratedFDeriv_on_ball_le hR hMt hana_p
      (by simpa [Mt] using hbound_p) hrN
    refine hderiv.trans (mul_le_mul_of_nonneg_left ?_ hMt)
    exact pow_le_pow_left₀ (by positivity) hratio r
  have hjet := hbin d (Metric.ball x R) (fun y => (L y).re) term x Mt D
    Metric.isOpen_ball (Metric.mem_ball_self hR) hLcont hMt hD1 hLder htermder word hlen
  have hgrow : F * Mt * D ^ N ≤ Ftot * Real.exp (Bcoef * t) := by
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
        F * (M * Real.exp (C * t)) * (K ^ N * Real.exp ((N : ℝ) * c * t))
          = (F * M * K ^ N) * (Real.exp (C * t) * Real.exp ((N : ℝ) * c * t)) := by
      ring
    rw [show Mt = M * Real.exp (C * t) from rfl, hDN, hprod, hexp_merge,
      show Ftot = F * M * K ^ N from rfl]
  exact logPlusNorm_le_affine hFtot hBcoef ht (hjet.trans hgrow)

end Hilbert16.AdditiveA
