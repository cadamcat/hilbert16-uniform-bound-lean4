import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagPaths.DerivBounds
/-! # Horizontal free jets from vertical logarithm jets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.FlagPaths

/-- On a holomorphic free path, pointwise vertical jets of the logarithm
bounded by a polynomial in the reference logarithm control horizontal
jets of the corresponding free input. The polynomial factors are
absorbed above a common reference floor.
Source: `02-flags.tex:389–407`. -/
theorem initialFreeJets_of_vertical_log_exists (B : ℝ) (BNonnegative : 0 ≤ B) (p N : ℕ) :
    ∃ floor : ℝ, ∀ {m k : ℕ} {F : FlagSignature m k} (P : FreePath F) (l : Fin k)
      (z : ℂ), z ∈ P.domain →
      let f := P.referenceLog (F.freeNode l) z.re
      floor ≤ f → (P.freeLog z l).re ≤ f + 1 →
      (∀ a, 1 ≤ a → a ≤ N →
        ‖realJet a (fun v => P.freeLog ((z.re : ℂ) + Complex.I * v) l) z.im‖ ≤
          B * f ^ p) →
      ∀ r, r ≤ N →
        ‖realJet r (fun u => Complex.exp (P.freeLog ((u : ℂ) + Complex.I * z.im) l)) z.re‖ ≤
          Real.exp (3 * f) := by
  let C := (N.factorial : ℝ) * 4 ^ N * (1 + B) ^ N
  obtain ⟨floor, late⟩ := eventually_atTop.mp
    (((Real.isLittleO_pow_exp_atTop (n := p * N)).const_mul_left C).bound one_pos)
  refine ⟨max 1 floor, ?_⟩
  intro m k F P l z inside
  dsimp only
  intro lower real vertical r order
  let f := P.referenceLog (F.freeNode l) z.re
  let h (w : ℂ) := P.freeLog w l
  let M := B * f ^ p
  have one : 1 ≤ f := (le_max_left _ _).trans lower
  have positive : 0 < f := zero_lt_one.trans_le one
  have analytic : AnalyticOnNhd ℂ h P.domain := fun w hw =>
    (analyticAt_pi_iff.mp (P.freeLog_analytic w hw)) l
  have holo : DifferentiableOn ℂ h P.domain := fun w hw => (analytic w hw).differentiableAt.differentiableWithinAt
  have smooth (n : ℕ) : ContDiffOn ℂ n h P.domain := analytic.contDiffOn_of_completeSpace
  have center : (z.re : ℂ) + Complex.I * z.im = z := by
    rw [mul_comm]
    exact Complex.re_add_im z
  have centerInside : (z.re : ℂ) + Complex.I * z.im ∈ P.domain := by rwa [center]
  have MNonnegative : 0 ≤ M := mul_nonneg BNonnegative (pow_nonneg positive.le _)
  have jets (a : ℕ) (ha : 1 ≤ a) (ar : a ≤ r) : ‖iteratedDeriv a h z‖ ≤ M := by
    have bound := vertical a ha (ar.trans order)
    change ‖realJet a (fun v => h ((z.re : ℂ) + Complex.I * v)) z.im‖ ≤
      B * f ^ p at bound
    rw [realJet_eq_iteratedDeriv, iteratedDeriv_vertical P.domain_open holo z.re centerInside,
      center, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul] at bound
    exact bound
  have power : (r.factorial : ℝ) * 4 ^ r * (1 + M) ^ r ≤ Real.exp f := by
    have maxBound : C * f ^ (p * N) ≤ Real.exp f :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, Real.abs_exp, one_mul] using
        (late f ((le_max_right _ _).trans lower)))
    have base : 1 + M ≤ (1 + B) * f ^ p := by
      rw [add_mul, one_mul]
      exact add_le_add (one_le_pow₀ one) le_rfl
    have fac : (r.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le order
    have exponent : 4 ^ r ≤ (4 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) order
    have changeBase : (1 + M) ^ r ≤ ((1 + B) * f ^ p) ^ N :=
      (pow_le_pow_right₀ (by linarith only [MNonnegative]) order).trans
        (pow_le_pow_left₀ (by linarith only [MNonnegative]) base _)
    refine (mul_le_mul (mul_le_mul fac exponent (by positivity) (by positivity)) changeBase
      (by positivity) (by positivity)).trans ?_
    simpa only [C, mul_pow, ← pow_mul, mul_assoc] using maxBound
  have budget := norm_iteratedDeriv_cexp_le P.domain_open smooth inside r MNonnegative jets
  have expHolo : DifferentiableOn ℂ (fun w => Complex.exp (h w)) P.domain := holo.cexp
  change ‖realJet r (fun u => Complex.exp (h ((u : ℂ) + Complex.I * z.im))) z.re‖ ≤ _
  rw [realJet_eq_iteratedDeriv, iteratedDeriv_horizontal P.domain_open expHolo z.im centerInside, center]
  refine budget.trans ?_
  rw [Complex.norm_exp]
  calc
    Real.exp (h z).re * ((r.factorial : ℝ) * 4 ^ r * (1 + M) ^ r) ≤ Real.exp (f + 1) * Real.exp f :=
      mul_le_mul (Real.exp_le_exp.mpr real) power (by positivity) (Real.exp_pos _).le
    _ ≤ Real.exp (3 * f) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [one])

#print axioms initialFreeJets_of_vertical_log_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
